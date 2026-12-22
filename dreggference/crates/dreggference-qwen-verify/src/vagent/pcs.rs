// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Reed-Solomon column commitment openings, verifier side.

#[allow(unused_imports)]
use super::absent::*;
#[allow(unused_imports)]
use super::ext4::*;
#[allow(unused_imports)]
use super::gkr::*;
#[allow(unused_imports)]
use super::layer::*;
#[allow(unused_imports)]
use super::params::*;
#[allow(unused_imports)]
use super::turn::*;
#[allow(unused_imports)]
use crate::field::*;
#[allow(unused_imports)]
use crate::par::*;
#[allow(unused_imports)]
use alloc::{
    borrow::ToOwned,
    boxed::Box,
    collections::{BTreeMap, BTreeSet},
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
#[allow(unused_imports)]
use core::fmt;
#[allow(unused_imports)]
use core::ops::{Add, Mul, Neg, Sub};
#[allow(unused_imports)]
use sha3::{
    digest::{ExtendableOutput, Update, XofReader},
    CShake256, CShake256Core,
};

pub(super) const PCS_LEAF_DOM: &[u8] = b"QW35-PCS-LEAF-V1";

pub(super) const PCS_NODE_DOM: &[u8] = b"QW35-PCS-NODE-V1";

/// Parameters for the succinct `Ext4` Coset-RS Matrix MLE PCS.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcsParams {
    /// Reed–Solomon LDE blowup factor `B` (`rho = 1 / B`; default `8`).
    pub blowup: usize,
    /// Number of queried coset columns `t_cols` (default `208` -> `103.5`b AHIV17 UD, `141`b query / `109`b BCIKS20 UD).
    pub t_cols: usize,
    /// Enable zero-knowledge column tail hiding (`h_hide >= t_cols`), salted leaves, and `Ext4` eval/prox mask rows.
    pub zk: bool,
    /// Maximum number of distinct multilinear evaluation claims opened against this commitment (`1..=4`).
    pub max_evals: usize,
}

impl PcsParams {
    pub const fn default_zk(max_evals: usize) -> Self {
        Self {
            blowup: 8,
            t_cols: 208,
            zk: true,
            max_evals,
        }
    }

    pub const fn default_public(max_evals: usize) -> Self {
        Self {
            blowup: 8,
            t_cols: 208,
            zk: false,
            max_evals,
        }
    }
}

/// Public matrix & code geometry derived deterministically from `(num_vars, params)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PcsShape {
    pub m: usize,
    pub mc: usize,
    pub mr: usize,
    pub c_data: usize,
    pub r_data: usize,
    pub w_poly: usize,
    pub n_pts: usize,
    pub blowup: usize,
    pub t_cols: usize,
    pub zk: bool,
    pub max_evals: usize,
    /// Total rows per column: `r_data + (if zk { 4 * max_evals + 4 } else { 0 })`.
    pub r_total: usize,
}

impl PcsShape {
    pub fn new(m: usize, params: PcsParams) -> Self {
        assert!(params.blowup.is_power_of_two() && params.blowup >= 2);
        assert!(params.max_evals >= 1 && params.max_evals <= 8);

        // Choose `mc in 0..=m` minimizing proof bytes `t_cols * r_total * 4 + (max_evals + 1) * w_poly * 16`
        // while keeping `w_poly` a power of two with `w_poly - c_data >= t_cols` when `zk = true`.
        let mut best: Option<(usize, usize, usize)> = None;
        let mc_min = if m >= 4 { 4 } else { 0 };
        let mc_max = m.min(11);
        for mc in mc_min..=mc_max {
            let c_data = 1usize << mc;
            let r_data = 1usize << (m - mc);
            let w_poly = if params.zk {
                (c_data + params.t_cols).next_power_of_two().max(c_data * 2)
            } else {
                c_data.max(64)
            };
            let n_mask = if params.zk {
                4 * params.max_evals + 4
            } else {
                0
            };
            let r_total = r_data + n_mask;
            let wire_est = params.t_cols * r_total * 4 + (params.max_evals + 1) * w_poly * 16;
            if best.is_none_or(|b| wire_est < b.0) {
                best = Some((wire_est, mc, w_poly));
            }
        }
        let (_, mc, w_poly) = best.unwrap();
        let mr = m - mc;
        let c_data = 1usize << mc;
        let r_data = 1usize << mr;
        let n_pts = params.blowup * w_poly;
        let r_total = r_data
            + if params.zk {
                4 * params.max_evals + 4
            } else {
                0
            };

        Self {
            m,
            mc,
            mr,
            c_data,
            r_data,
            w_poly,
            n_pts,
            blowup: params.blowup,
            t_cols: params.t_cols.min(n_pts),
            zk: params.zk,
            max_evals: params.max_evals,
            r_total,
        }
    }

    #[inline]
    pub fn ev_mask_row_start(&self, eval_idx: usize) -> usize {
        debug_assert!(self.zk && eval_idx < self.max_evals);
        self.r_data + 4 * eval_idx
    }

    #[inline]
    pub fn prox_mask_row_start(&self) -> usize {
        debug_assert!(self.zk);
        self.r_data + 4 * self.max_evals
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let m = cur.read_u8()? as usize;
        let lg_blow = cur.read_u8()? as u32;
        let t_cols = cur.read_u32()? as usize;
        let zk_byte = cur.read_u8()?;
        if zk_byte > 1 {
            return Err("non-canonical PcsShape zk byte".to_string());
        }
        let zk = zk_byte == 1;
        let max_evals = cur.read_u8()? as usize;
        if m > 26
            || !(1..=6).contains(&lg_blow)
            || max_evals == 0
            || max_evals > 8
            || t_cols == 0
            || t_cols > 4096
        {
            return Err("invalid PcsShape parameters".to_string());
        }
        Ok(Self::new(
            m,
            PcsParams {
                blowup: 1usize << lg_blow,
                t_cols,
                zk,
                max_evals,
            },
        ))
    }
}

/// Deduplicated bottom-up `cSHAKE256` Merkle multiproof for sorted unique column indices.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleMultiProof {
    pub aux_hashes: Vec<[u8; 32]>,
}

impl MerkleMultiProof {
    pub fn verify(
        &self,
        expected_root: &[u8; 32],
        n_leaves: usize,
        sorted_indices: &[usize],
        leaf_hashes: &[[u8; 32]],
    ) -> bool {
        if !n_leaves.is_power_of_two()
            || sorted_indices.is_empty()
            || sorted_indices.len() != leaf_hashes.len()
        {
            return false;
        }
        for w in sorted_indices.windows(2) {
            if w[0] >= w[1] {
                return false;
            }
        }
        if *sorted_indices.last().unwrap() >= n_leaves {
            return false;
        }

        let num_levels = n_leaves.trailing_zeros() as usize;
        let mut cur_nodes: Vec<(usize, [u8; 32])> = sorted_indices
            .iter()
            .copied()
            .zip(leaf_hashes.iter().copied())
            .collect();
        let mut aux_pos = 0usize;

        for level in 0..num_levels {
            let mut next_nodes = Vec::with_capacity(cur_nodes.len().div_ceil(2));
            let mut k = 0;
            while k < cur_nodes.len() {
                let (idx, hash) = cur_nodes[k];
                let sib = idx ^ 1;
                let (left, right) = if k + 1 < cur_nodes.len() && cur_nodes[k + 1].0 == sib {
                    let sib_hash = cur_nodes[k + 1].1;
                    k += 2;
                    (hash, sib_hash)
                } else {
                    if aux_pos >= self.aux_hashes.len() {
                        return false;
                    }
                    let sib_hash = self.aux_hashes[aux_pos];
                    aux_pos += 1;
                    k += 1;
                    if (idx & 1) == 0 {
                        (hash, sib_hash)
                    } else {
                        (sib_hash, hash)
                    }
                };
                let parent =
                    merkle_node_cshake(PCS_NODE_DOM, level as u8, (idx >> 1) as u32, &left, &right);
                next_nodes.push((idx >> 1, parent));
            }
            cur_nodes = next_nodes;
        }

        aux_pos == self.aux_hashes.len() && cur_nodes.len() == 1 && &cur_nodes[0].1 == expected_root
    }

    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let cnt = cur.read_u32()? as usize;
        if cnt > 200_000 {
            return Err(format!("excessive multiproof aux count {cnt}"));
        }
        let mut aux_hashes = Vec::with_capacity(cnt);
        for _ in 0..cnt {
            aux_hashes.push(cur.read_arr32()?);
        }
        Ok(Self { aux_hashes })
    }
}

/// Single multilinear evaluation claim `f_mle(point) == value`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MleEvalClaim {
    pub point: Vec<Ext4>,
    pub value: Ext4,
}

/// Per-claim degree-`< w_poly` `Ext4` evaluation polynomial + optional ZK inner-product mask scalar.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ClaimEvalOpening {
    pub s_mask: Ext4,
    pub u_eval_coeffs: Vec<Ext4>,
}

/// Self-contained succinct PCS opening proof (`to_bytes` / `from_bytes`, zero witness access).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PcsOpeningProof {
    pub shape: PcsShape,
    pub claim_openings: Vec<ClaimEvalOpening>,
    pub u_prox_coeffs: Vec<Ext4>,
    pub opened_salts: Vec<[u8; 16]>,
    /// `[t_cols * r_total]` opened column entries (`col_k` contiguous of length `r_total`).
    pub opened_cols: Vec<u32>,
    pub multiproof: MerkleMultiProof,
}

impl PcsOpeningProof {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let shape = PcsShape::read_from(cur)?;
        let num_claims = cur.read_u32()? as usize;
        if num_claims == 0 || num_claims > shape.max_evals {
            return Err(format!(
                "invalid num_claims {num_claims} > {}",
                shape.max_evals
            ));
        }
        let total_cells = shape
            .t_cols
            .checked_mul(shape.r_total)
            .ok_or_else(|| "PcsOpeningProof total_cells overflow".to_string())?;
        let min_poly_bytes = (num_claims + 1)
            .checked_mul(shape.w_poly)
            .and_then(|n| n.checked_mul(16))
            .ok_or_else(|| "PcsOpeningProof poly byte count overflow".to_string())?;
        let min_col_bytes = total_cells
            .checked_mul(4)
            .ok_or_else(|| "PcsOpeningProof col byte count overflow".to_string())?;
        let min_salt_bytes = if shape.zk { shape.t_cols * 16 } else { 0 };
        let min_required = min_poly_bytes
            .checked_add(min_col_bytes)
            .and_then(|n| n.checked_add(min_salt_bytes))
            .ok_or_else(|| "PcsOpeningProof min_required overflow".to_string())?;
        if cur.remaining() < min_required {
            return Err("truncated PcsOpeningProof wire buffer before allocation".to_string());
        }
        let mut claim_openings = Vec::with_capacity(num_claims);
        for _ in 0..num_claims {
            let s_mask = if shape.zk {
                cur.read_ext4()?
            } else {
                Ext4::ZERO
            };
            let mut u_eval_coeffs = Vec::with_capacity(shape.w_poly);
            for _ in 0..shape.w_poly {
                u_eval_coeffs.push(cur.read_ext4()?);
            }
            claim_openings.push(ClaimEvalOpening {
                s_mask,
                u_eval_coeffs,
            });
        }
        let mut u_prox_coeffs = Vec::with_capacity(shape.w_poly);
        for _ in 0..shape.w_poly {
            u_prox_coeffs.push(cur.read_ext4()?);
        }
        let mut opened_salts = Vec::with_capacity(shape.t_cols);
        if shape.zk {
            for _ in 0..shape.t_cols {
                opened_salts.push(cur.read_exact(16)?.try_into().unwrap());
            }
        } else {
            opened_salts.resize(shape.t_cols, [0u8; 16]);
        }
        let mut opened_cols = Vec::with_capacity(total_cells);
        for _ in 0..total_cells {
            opened_cols.push(cur.read_bb()?);
        }
        let multiproof = MerkleMultiProof::read_from(cur)?;
        Ok(Self {
            shape,
            claim_openings,
            u_prox_coeffs,
            opened_salts,
            opened_cols,
            multiproof,
        })
    }
}

#[inline]
pub(super) fn hash_pcs_column(j: usize, salt: &[u8; 16], col: &[u32]) -> [u8; 32] {
    let mut buf = Vec::with_capacity(4 + 16 + col.len() * 4);
    buf.extend_from_slice(&(j as u32).to_le_bytes());
    buf.extend_from_slice(salt);
    for &v in col {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    cshake256_32(PCS_LEAF_DOM, &buf)
}

#[inline]
pub(super) fn pack_4_bb_col_as_ext4(col: &[u32], start_row: usize) -> Ext4 {
    Ext4([
        col[start_row],
        col[start_row + 1],
        col[start_row + 2],
        col[start_row + 3],
    ])
}

/// Standalone succinct PCS verifier (`0` access to secret witness).
pub fn verify_pcs_claims(
    expected_root: &[u8; 32],
    expected_shape: PcsShape,
    claims: &[MleEvalClaim],
    proof: &PcsOpeningProof,
    tr: &mut CShakeTranscript,
) -> Result<(), String> {
    if proof.shape != expected_shape {
        return Err("PCS shape mismatch".to_string());
    }
    let shape = proof.shape;
    if claims.is_empty()
        || claims.len() != proof.claim_openings.len()
        || claims.len() > shape.max_evals
    {
        return Err("PCS claim count mismatch".to_string());
    }
    if proof.u_prox_coeffs.len() != shape.w_poly
        || proof.opened_salts.len() != shape.t_cols
        || proof.opened_cols.len() != shape.t_cols * shape.r_total
    {
        return Err("PCS proof array length mismatch".to_string());
    }
    if proof.opened_cols.iter().any(|&v| v >= P_U32) {
        return Err("non-canonical BabyBear value in opened column".to_string());
    }

    tr.absorb_root(b"pcs_open_root", expected_root);
    tr.absorb_u32(b"pcs_num_claims", claims.len() as u32);

    let fwd_tw_w = precompute_twiddles_bb(shape.w_poly, false);
    let fwd_tw_n = precompute_twiddles_bb(shape.n_pts, false);
    let zeta_pows: Vec<u32> = (0..shape.w_poly).map(|k| bpow(G_PRIM, k as u64)).collect();

    let mut eq_rows = Vec::with_capacity(claims.len());
    let mut betas_zk = Vec::with_capacity(claims.len());
    let mut u_eval_ldes = Vec::with_capacity(claims.len());

    // 1. Replay per-claim transcript & check subgroup `H_0` inner-product equation:
    //    `sum_{c < c_data} u_eval(H_0[c]) * eq(z_col, c) == claim.value + beta_zk * s_mask`.
    for (idx, (claim, co)) in claims.iter().zip(proof.claim_openings.iter()).enumerate() {
        let _ = idx;
        if claim.point.len() != shape.m || co.u_eval_coeffs.len() != shape.w_poly {
            return Err("PCS claim point/poly length mismatch".to_string());
        }
        tr.absorb_ext4_slice(b"pcs_claim_pt", &claim.point);
        tr.absorb_ext4(b"pcs_claim_val", claim.value);

        let beta = if shape.zk {
            tr.absorb_ext4(b"pcs_s_mask", co.s_mask);
            tr.squeeze_ext4(b"pcs_beta_zk", true)
        } else {
            Ext4::ZERO
        };
        tr.absorb_ext4_slice(b"pcs_u_eval", &co.u_eval_coeffs);

        // Evaluate `u_eval_coeffs` on `H_0` via 1 fast `w_poly`-point `Ext4` NTT.
        let mut eval_h0 = co.u_eval_coeffs.clone();
        ntt_ext4_in_place(&mut eval_h0, &fwd_tw_w);

        let eq_col = build_eq_table_lsb_ext4(&claim.point[..shape.mc]);
        let mut lhs = Ext4::ZERO;
        for c in 0..shape.c_data {
            lhs = lhs.add(eval_h0[c].mul(eq_col[c]));
        }
        let rhs = if shape.zk {
            claim.value.add(beta.mul(co.s_mask))
        } else {
            claim.value
        };
        if lhs != rhs {
            return Err("PCS H_0 multilinear evaluation sum mismatch".to_string());
        }

        // Evaluate `u_eval_coeffs` on coset `D` via 1 `n_pts`-point `Ext4` NTT.
        let mut lde = vec![Ext4::ZERO; shape.n_pts];
        for k in 0..shape.w_poly {
            lde[k] = co.u_eval_coeffs[k].scale_bb(zeta_pows[k]);
        }
        ntt_ext4_in_place(&mut lde, &fwd_tw_n);

        eq_rows.push(build_eq_table_lsb_ext4(&claim.point[shape.mc..]));
        betas_zk.push(beta);
        u_eval_ldes.push(lde);
    }

    // 2. Replay proximity challenge & evaluate `u_prox` on coset `D`.
    let non_prox_rows = if shape.zk {
        shape.prox_mask_row_start()
    } else {
        shape.r_data
    };
    let gammas = tr.squeeze_ext4_vec(b"pcs_prox_gamma", non_prox_rows, false);
    tr.absorb_ext4_slice(b"pcs_u_prox", &proof.u_prox_coeffs);

    let indices = tr.squeeze_distinct_indices(b"pcs_col_queries", shape.n_pts, shape.t_cols);

    let mut u_prox_lde = vec![Ext4::ZERO; shape.n_pts];
    for k in 0..shape.w_poly {
        u_prox_lde[k] = proof.u_prox_coeffs[k].scale_bb(zeta_pows[k]);
    }
    ntt_ext4_in_place(&mut u_prox_lde, &fwd_tw_n);

    // 3. Verify `cSHAKE256` Merkle multiproof of all `t_cols` queried columns against `expected_root`.
    let leaf_hashes: Vec<[u8; 32]> = (0..shape.t_cols)
        .map(|qi| {
            let j = indices[qi];
            let salt = if shape.zk {
                &proof.opened_salts[qi]
            } else {
                &[0u8; 16]
            };
            let col = &proof.opened_cols[qi * shape.r_total..(qi + 1) * shape.r_total];
            hash_pcs_column(j, salt, col)
        })
        .collect();
    if !proof
        .multiproof
        .verify(expected_root, shape.n_pts, &indices, &leaf_hashes)
    {
        return Err("PCS cSHAKE256 Merkle multiproof verification failed".to_string());
    }

    // 4. Check proximity & evaluation linear-combination consistency at all `t_cols` opened columns.
    for (qi, &j) in indices.iter().enumerate() {
        let col = &proof.opened_cols[qi * shape.r_total..(qi + 1) * shape.r_total];

        // 4a. Proximity equation at column `j`
        let mut prox_acc = [0u128; 4];
        for r in 0..non_prox_rows {
            let cv = col[r] as u128;
            let g = gammas[r];
            prox_acc[0] += cv * (g.0[0] as u128);
            prox_acc[1] += cv * (g.0[1] as u128);
            prox_acc[2] += cv * (g.0[2] as u128);
            prox_acc[3] += cv * (g.0[3] as u128);
            if (r & 15) == 15 {
                prox_acc[0] %= P as u128;
                prox_acc[1] %= P as u128;
                prox_acc[2] %= P as u128;
                prox_acc[3] %= P as u128;
            }
        }
        let mut col_prox = Ext4([
            (prox_acc[0] % (P as u128)) as u32,
            (prox_acc[1] % (P as u128)) as u32,
            (prox_acc[2] % (P as u128)) as u32,
            (prox_acc[3] % (P as u128)) as u32,
        ]);
        if shape.zk {
            col_prox = col_prox.add(pack_4_bb_col_as_ext4(col, shape.prox_mask_row_start()));
        }
        if col_prox != u_prox_lde[j] {
            return Err(format!(
                "PCS proximity column check failed at query {qi} (col {j})"
            ));
        }

        // 4b. Evaluation equation(s) at column `j`
        for ci in 0..claims.len() {
            let eq_r = &eq_rows[ci];
            let mut ev_acc = [0u128; 4];
            for r in 0..shape.r_data {
                let cv = col[r] as u128;
                let w = eq_r[r];
                ev_acc[0] += cv * (w.0[0] as u128);
                ev_acc[1] += cv * (w.0[1] as u128);
                ev_acc[2] += cv * (w.0[2] as u128);
                ev_acc[3] += cv * (w.0[3] as u128);
                if (r & 15) == 15 {
                    ev_acc[0] %= P as u128;
                    ev_acc[1] %= P as u128;
                    ev_acc[2] %= P as u128;
                    ev_acc[3] %= P as u128;
                }
            }
            let mut col_ev = Ext4([
                (ev_acc[0] % (P as u128)) as u32,
                (ev_acc[1] % (P as u128)) as u32,
                (ev_acc[2] % (P as u128)) as u32,
                (ev_acc[3] % (P as u128)) as u32,
            ]);
            if shape.zk {
                let f_ev_j = pack_4_bb_col_as_ext4(col, shape.ev_mask_row_start(ci));
                col_ev = col_ev.add(betas_zk[ci].mul(f_ev_j));
            }
            if col_ev != u_eval_ldes[ci][j] {
                return Err(format!(
                    "PCS evaluation column check failed on claim {ci} at query {qi} (col {j})"
                ));
            }
        }
    }

    Ok(())
}
