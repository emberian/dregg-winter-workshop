// SPDX-License-Identifier: AGPL-3.0-or-later
//! The proof of one gated-DeltaNet layer.

#[allow(unused_imports)]
use super::absent::*;
#[allow(unused_imports)]
use super::ext4::*;
#[allow(unused_imports)]
use super::gkr::*;
#[allow(unused_imports)]
use super::params::*;
#[allow(unused_imports)]
use super::pcs::*;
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

/// Self-contained succinct proof for a full-width `Gated DeltaNet` WY chunk (`H_v = 16` or `H_v = 48 -> 64`)
/// + `MXFP4` E2M1 delayed-bind 0-mul Horner projection + `U1` boundary residual weld.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SuccinctGdnLayerProof {
    pub audited_layer: usize,
    pub h_pad: usize,
    pub c_len: usize,
    pub wy_cols: usize,
    pub mxfp4_j_pad: usize,
    pub mxfp4_k_pad: usize,

    // Weight registry tie (`layer_weight_path` to global `weight_root` + sibling tensor digests)
    pub layer_weight_path: MerkleSinglePath,
    pub layer_tensor_digests: Vec<[u8; 32]>,
    pub gate_proj_tensor_slot: usize,
    pub q_pcs_root: [u8; 32],
    pub s_pcs_root: [u8; 32],

    // ZK Witness PCS roots
    pub l_pcs_root: [u8; 32],
    pub rhs_pcs_root: [u8; 32],
    pub uw_pcs_root: [u8; 32],
    pub rem_pcs_root: [u8; 32],
    pub mult_pcs_root: [u8; 32],
    pub x_ln2_pcs_root: [u8; 32],
    pub y_gate_pcs_root: [u8; 32],
    pub delta_gdn_pcs_root: [u8; 32],
    pub delta_mlp_pcs_root: [u8; 32],

    // 1. GDN WY `L · UW == M_wy*(RHS - UW) + 2048 - R_rem` + SLT zerocheck + D1b `[0, 4096)` range proof
    pub rhs_eval_at_z: Ext4,
    pub uw_eval_at_z: Ext4,
    pub rem_eval_at_z: Ext4,
    pub wy_gruen_proof: GruenMode2Ext4Proof,
    pub slt_zero_proof: GruenMode2Ext4Proof,
    pub d1b_rem_proof: D1bRangeExt4Proof,

    // 2. Pretrained `MXFP4` E2M1 delayed-bind 0-mul Horner proof (`1024 -> 3584/4096` or `2560/4096 -> 640/1024`)
    pub mxfp4_proof: Mxfp4DelayedBjkExt4Proof,

    // 3. `U1` Boundary Residual Weld (`B_{l* + 1}(z_b) == B_{l*}(z_b) + delta_gdn(z_b) + delta_mlp(z_b)`)
    pub b_in_eval: Ext4,
    pub b_out_eval: Ext4,
    pub delta_gdn_eval: Ext4,
    pub delta_mlp_eval: Ext4,

    // 4. Succinct `Ext4` Coset-RS PCS opening proofs (`0` witness access)
    pub l_pcs_proof: PcsOpeningProof,
    pub rhs_pcs_proof: PcsOpeningProof,
    pub uw_pcs_proof: PcsOpeningProof,
    pub rem_pcs_proof: PcsOpeningProof,
    pub mult_pcs_proof: PcsOpeningProof,
    pub q_pcs_proof: PcsOpeningProof,
    pub s_pcs_proof: PcsOpeningProof,
    pub x_ln2_pcs_proof: PcsOpeningProof,
    pub y_gate_pcs_proof: PcsOpeningProof,
    pub b_in_pcs_proof: PcsOpeningProof,
    pub b_out_pcs_proof: PcsOpeningProof,
    pub delta_gdn_pcs_proof: PcsOpeningProof,
    pub delta_mlp_pcs_proof: PcsOpeningProof,
}

impl SuccinctGdnLayerProof {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let audited_layer = cur.read_u32()? as usize;
        let h_pad = cur.read_u32()? as usize;
        let c_len = cur.read_u32()? as usize;
        let wy_cols = cur.read_u32()? as usize;
        let mxfp4_j_pad = cur.read_u32()? as usize;
        let mxfp4_k_pad = cur.read_u32()? as usize;

        let path_idx = cur.read_u32()? as usize;
        let path_leaf = cur.read_arr32()?;
        let sib_len = cur.read_u32()? as usize;
        if sib_len > 32 {
            return Err("invalid layer_weight_path sibling len".to_string());
        }
        let mut siblings = Vec::with_capacity(sib_len);
        for _ in 0..sib_len {
            siblings.push(cur.read_arr32()?);
        }
        let td_len = cur.read_u32()? as usize;
        if td_len > 32 {
            return Err("invalid layer_tensor_digests len".to_string());
        }
        let mut layer_tensor_digests = Vec::with_capacity(td_len);
        for _ in 0..td_len {
            layer_tensor_digests.push(cur.read_arr32()?);
        }
        let gate_proj_tensor_slot = cur.read_u32()? as usize;

        let q_pcs_root = cur.read_arr32()?;
        let s_pcs_root = cur.read_arr32()?;
        let l_pcs_root = cur.read_arr32()?;
        let rhs_pcs_root = cur.read_arr32()?;
        let uw_pcs_root = cur.read_arr32()?;
        let rem_pcs_root = cur.read_arr32()?;
        let mult_pcs_root = cur.read_arr32()?;
        let x_ln2_pcs_root = cur.read_arr32()?;
        let y_gate_pcs_root = cur.read_arr32()?;
        let delta_gdn_pcs_root = cur.read_arr32()?;
        let delta_mlp_pcs_root = cur.read_arr32()?;

        let rhs_eval_at_z = cur.read_ext4()?;
        let uw_eval_at_z = cur.read_ext4()?;
        let rem_eval_at_z = cur.read_ext4()?;
        let b_in_eval = cur.read_ext4()?;
        let b_out_eval = cur.read_ext4()?;
        let delta_gdn_eval = cur.read_ext4()?;
        let delta_mlp_eval = cur.read_ext4()?;

        let wy_gruen_proof = GruenMode2Ext4Proof::read_from(cur)?;
        let slt_zero_proof = GruenMode2Ext4Proof::read_from(cur)?;
        let d1b_rem_proof = D1bRangeExt4Proof::read_from(cur)?;
        let mxfp4_proof = Mxfp4DelayedBjkExt4Proof::read_from(cur)?;

        let l_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let rhs_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let uw_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let rem_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let mult_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let q_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let s_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let x_ln2_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let y_gate_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let b_in_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let b_out_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let delta_gdn_pcs_proof = PcsOpeningProof::read_from(cur)?;
        let delta_mlp_pcs_proof = PcsOpeningProof::read_from(cur)?;

        Ok(Self {
            audited_layer,
            h_pad,
            c_len,
            wy_cols,
            mxfp4_j_pad,
            mxfp4_k_pad,
            layer_weight_path: MerkleSinglePath {
                index: path_idx,
                leaf: path_leaf,
                siblings,
            },
            layer_tensor_digests,
            gate_proj_tensor_slot,
            q_pcs_root,
            s_pcs_root,
            l_pcs_root,
            rhs_pcs_root,
            uw_pcs_root,
            rem_pcs_root,
            mult_pcs_root,
            x_ln2_pcs_root,
            y_gate_pcs_root,
            delta_gdn_pcs_root,
            delta_mlp_pcs_root,
            rhs_eval_at_z,
            uw_eval_at_z,
            rem_eval_at_z,
            wy_gruen_proof,
            slt_zero_proof,
            d1b_rem_proof,
            mxfp4_proof,
            b_in_eval,
            b_out_eval,
            delta_gdn_eval,
            delta_mlp_eval,
            l_pcs_proof,
            rhs_pcs_proof,
            uw_pcs_proof,
            rem_pcs_proof,
            mult_pcs_proof,
            q_pcs_proof,
            s_pcs_proof,
            x_ln2_pcs_proof,
            y_gate_pcs_proof,
            b_in_pcs_proof,
            b_out_pcs_proof,
            delta_gdn_pcs_proof,
            delta_mlp_pcs_proof,
        })
    }
}

/// Public statement verified by [`verify_audited_gdn_layer_standalone`].
pub struct AuditedGdnLayerVerifyStmt<'a> {
    pub expected_weight_root: &'a [u8; 32],
    pub expected_b_in_root: &'a [u8; 32],
    pub expected_b_out_root: &'a [u8; 32],
    pub expected_audited_layer: usize,
    pub expected_q_s_binding: &'a [u8; 32],
    pub bnd_vars: usize,
}

/// Standalone succinct verifier for `SuccinctGdnLayerProof` using `(weight_root, b_in_root, b_out_root, bnd_vars, proof)`.
pub fn verify_audited_gdn_layer_standalone(
    stmt: &AuditedGdnLayerVerifyStmt<'_>,
    proof: &SuccinctGdnLayerProof,
    tr: &mut CShakeTranscript,
) -> Result<(), String> {
    let AuditedGdnLayerVerifyStmt {
        expected_weight_root,
        expected_b_in_root,
        expected_b_out_root,
        expected_audited_layer,
        expected_q_s_binding,
        bnd_vars,
    } = *stmt;
    if proof.audited_layer != expected_audited_layer {
        return Err("audited_layer mismatch".to_string());
    }
    if !proof.h_pad.is_power_of_two()
        || !proof.c_len.is_power_of_two()
        || !proof.wy_cols.is_power_of_two()
        || !proof.mxfp4_j_pad.is_power_of_two()
        || !proof.mxfp4_k_pad.is_power_of_two()
    {
        return Err("non-power-of-two layer proof dimensions".to_string());
    }

    // 0. Verify offline `weight_root` authentication path & `(q_pcs_root, s_pcs_root)` binding.
    if proof.gate_proj_tensor_slot >= proof.layer_tensor_digests.len()
        || proof.layer_weight_path.index != proof.audited_layer
    {
        return Err("invalid gate_proj_tensor_slot or layer_weight_path index".to_string());
    }
    let mut layer_buf = Vec::with_capacity(4 + proof.layer_tensor_digests.len() * 32);
    layer_buf.extend_from_slice(&(proof.audited_layer as u32).to_le_bytes());
    for d in &proof.layer_tensor_digests {
        layer_buf.extend_from_slice(d);
    }
    let recomputed_leaf = cshake256_32(b"QW35-LAYER-WEIGHT-LEAF-V1", &layer_buf);
    if recomputed_leaf != proof.layer_weight_path.leaf {
        return Err("layer weight leaf hash mismatch".to_string());
    }
    let num_weight_leaves = 1usize << proof.layer_weight_path.siblings.len();
    if !proof.layer_weight_path.verify(
        b"QW35-GLOBAL-WEIGHT-TREE-V1",
        expected_weight_root,
        num_weight_leaves,
    ) {
        return Err("global weight_root Merkle path verification failed".to_string());
    }
    let mut qs_bind_in = [0u8; 96];
    qs_bind_in[0..32].copy_from_slice(&proof.layer_tensor_digests[proof.gate_proj_tensor_slot]);
    qs_bind_in[32..64].copy_from_slice(&proof.q_pcs_root);
    qs_bind_in[64..96].copy_from_slice(&proof.s_pcs_root);
    if &cshake256_32(b"QW35-QS-PCS-BIND-V1", &qs_bind_in) != expected_q_s_binding {
        return Err(
            "pretrained MXFP4 (q_pcs_root, s_pcs_root) weight binding mismatch".to_string(),
        );
    }

    // Replay Fiat–Shamir transcript identically.
    tr.absorb_root(b"stmt_weight_root", expected_weight_root);
    tr.absorb_root(b"stmt_b_in_root", expected_b_in_root);
    tr.absorb_root(b"stmt_b_out_root", expected_b_out_root);
    tr.absorb_u32(b"stmt_audited_layer", proof.audited_layer as u32);
    for r in [
        &proof.q_pcs_root,
        &proof.s_pcs_root,
        &proof.l_pcs_root,
        &proof.rhs_pcs_root,
        &proof.uw_pcs_root,
        &proof.rem_pcs_root,
        &proof.mult_pcs_root,
        &proof.x_ln2_pcs_root,
        &proof.y_gate_pcs_root,
        &proof.delta_gdn_pcs_root,
        &proof.delta_mlp_pcs_root,
    ] {
        tr.absorb_root(b"wit_pcs_root", r);
    }

    let log_h = proof.h_pad.trailing_zeros() as usize;
    let log_c = proof.c_len.trailing_zeros() as usize;
    let log_col = proof.wy_cols.trailing_zeros() as usize;
    let m_wy_wit = log_h + log_c + log_col;
    let m_wy_tab = WY_SHIFT as usize;

    // 1. Verify GDN WY equation: `expected_wy_claim == M_wy*(RHS(z) - UW(z)) + 2048 - R_rem(z)`.
    let z_h = tr.squeeze_ext4_vec(b"wy_zh", log_h, true);
    let z_i = tr.squeeze_ext4_vec(b"wy_zi", log_c, true);
    let z_k = tr.squeeze_ext4_vec(b"wy_zk", log_col, true);
    let mut z_hik = Vec::with_capacity(m_wy_wit);
    z_hik.extend_from_slice(&z_h);
    z_hik.extend_from_slice(&z_i);
    z_hik.extend_from_slice(&z_k);

    tr.absorb_ext4(b"wy_rhs_z", proof.rhs_eval_at_z);
    tr.absorb_ext4(b"wy_uw_z", proof.uw_eval_at_z);
    tr.absorb_ext4(b"wy_rem_z", proof.rem_eval_at_z);

    let expected_wy_claim = proof
        .rhs_eval_at_z
        .sub(proof.uw_eval_at_z)
        .scale_bb(WY_SCALE as u32)
        .add(Ext4::from_bb((WY_SCALE / 2) as u32))
        .sub(proof.rem_eval_at_z);

    let wy_chals =
        verify_gruen_einsum_mode2_ext4(expected_wy_claim, &z_h, &proof.wy_gruen_proof, tr)?;
    let ch_h = &wy_chals[..log_h];
    let ch_j = &wy_chals[log_h..];

    let (slt_pt, slt_l_eval) =
        verify_strict_lower_tri_ext4(log_h, log_c, &proof.slt_zero_proof, tr)?;
    if proof.d1b_rem_proof.m_wit != m_wy_wit || proof.d1b_rem_proof.m_tab != m_wy_tab {
        return Err("D1b dimensions mismatch".to_string());
    }
    let d1b_leaf_pt = verify_d1b_range_ext4(&proof.d1b_rem_proof, tr)?;

    // 2. Verify `MXFP4` E2M1 delayed-bind 0-mul Horner sumcheck.
    let log_j = proof.mxfp4_j_pad.trailing_zeros() as usize;
    let log_k = proof.mxfp4_k_pad.trailing_zeros() as usize;
    let r_i_mxfp4 = tr.squeeze_ext4_vec(b"mxfp4_ri", log_c, true);
    let r_j_mxfp4 = tr.squeeze_ext4_vec(b"mxfp4_rj_out", log_j, true);
    let mxfp4_chals = verify_mxfp4_delayed_bjk_horner_ext4(
        proof.mxfp4_proof.claim,
        &r_j_mxfp4,
        &proof.mxfp4_proof,
        tr,
    )?;

    // 3. Verify `U1` Boundary Residual Weld: `b_out_eval == b_in_eval + delta_gdn_eval + delta_mlp_eval`.
    let z_bnd = tr.squeeze_ext4_vec(b"u1_bnd_pt", bnd_vars, true);
    tr.absorb_ext4(b"bnd_in_v", proof.b_in_eval);
    tr.absorb_ext4(b"bnd_out_v", proof.b_out_eval);
    tr.absorb_ext4(b"bnd_dg_v", proof.delta_gdn_eval);
    tr.absorb_ext4(b"bnd_dm_v", proof.delta_mlp_eval);
    if proof.b_out_eval
        != proof
            .b_in_eval
            .add(proof.delta_gdn_eval)
            .add(proof.delta_mlp_eval)
    {
        return Err(
            "U1 boundary residual weld mismatch (B_{l+1} != B_l + delta_gdn + delta_mlp)"
                .to_string(),
        );
    }

    // 4. Verify all 13 Succinct `Ext4` Coset-RS PCS openings (`>= 103.5`b AHIV17 UD).
    let mut l_pt1 = Vec::with_capacity(log_h + 2 * log_c);
    l_pt1.extend_from_slice(ch_h);
    l_pt1.extend_from_slice(&z_i);
    l_pt1.extend_from_slice(ch_j);

    let mut uw_pt2 = Vec::with_capacity(m_wy_wit);
    uw_pt2.extend_from_slice(ch_h);
    uw_pt2.extend_from_slice(ch_j);
    uw_pt2.extend_from_slice(&z_k);

    verify_pcs_claims(
        &proof.l_pcs_root,
        PcsShape::new(log_h + 2 * log_c, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: l_pt1,
                value: proof.wy_gruen_proof.terminal_openings.0,
            },
            MleEvalClaim {
                point: slt_pt,
                value: slt_l_eval,
            },
        ],
        &proof.l_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.rhs_pcs_root,
        PcsShape::new(m_wy_wit, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_hik.clone(),
            value: proof.rhs_eval_at_z,
        }],
        &proof.rhs_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.uw_pcs_root,
        PcsShape::new(m_wy_wit, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_hik.clone(),
                value: proof.uw_eval_at_z,
            },
            MleEvalClaim {
                point: uw_pt2,
                value: proof.wy_gruen_proof.terminal_openings.1,
            },
        ],
        &proof.uw_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.rem_pcs_root,
        PcsShape::new(m_wy_wit, PcsParams::default_zk(2)),
        &[
            MleEvalClaim {
                point: z_hik,
                value: proof.rem_eval_at_z,
            },
            MleEvalClaim {
                point: d1b_leaf_pt.clone(),
                value: proof.d1b_rem_proof.rem_leaf_eval,
            },
        ],
        &proof.rem_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.mult_pcs_root,
        PcsShape::new(m_wy_tab, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: d1b_leaf_pt[..m_wy_tab].to_vec(),
            value: proof.d1b_rem_proof.mult_leaf_eval,
        }],
        &proof.mult_pcs_proof,
        tr,
    )?;

    let mut pt_q = Vec::with_capacity(5 + log_j + log_k);
    pt_q.extend_from_slice(&mxfp4_chals.chals_b);
    pt_q.extend_from_slice(&mxfp4_chals.chals_j);
    pt_q.extend_from_slice(&mxfp4_chals.chals_k);

    let mut pt_s = Vec::with_capacity(log_j + log_k);
    pt_s.extend_from_slice(&mxfp4_chals.chals_j);
    pt_s.extend_from_slice(&mxfp4_chals.chals_k);

    let mut pt_x = Vec::with_capacity(log_c + 5 + log_k);
    pt_x.extend_from_slice(&r_i_mxfp4);
    pt_x.extend_from_slice(&mxfp4_chals.chals_b);
    pt_x.extend_from_slice(&mxfp4_chals.chals_k);

    let mut pt_y = Vec::with_capacity(log_c + log_j);
    pt_y.extend_from_slice(&r_i_mxfp4);
    pt_y.extend_from_slice(&r_j_mxfp4);

    verify_pcs_claims(
        &proof.q_pcs_root,
        PcsShape::new(5 + log_j + log_k, PcsParams::default_public(1)),
        &[MleEvalClaim {
            point: pt_q,
            value: proof.mxfp4_proof.finals.1,
        }],
        &proof.q_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.s_pcs_root,
        PcsShape::new(log_j + log_k, PcsParams::default_public(1)),
        &[MleEvalClaim {
            point: pt_s,
            value: proof.mxfp4_proof.finals.2,
        }],
        &proof.s_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.x_ln2_pcs_root,
        PcsShape::new(log_c + 5 + log_k, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: pt_x,
            value: proof.mxfp4_proof.finals.0,
        }],
        &proof.x_ln2_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.y_gate_pcs_root,
        PcsShape::new(log_c + log_j, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: pt_y,
            value: proof.mxfp4_proof.claim,
        }],
        &proof.y_gate_pcs_proof,
        tr,
    )?;

    verify_pcs_claims(
        expected_b_in_root,
        PcsShape::new(bnd_vars, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_bnd.clone(),
            value: proof.b_in_eval,
        }],
        &proof.b_in_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        expected_b_out_root,
        PcsShape::new(bnd_vars, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_bnd.clone(),
            value: proof.b_out_eval,
        }],
        &proof.b_out_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.delta_gdn_pcs_root,
        PcsShape::new(bnd_vars, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_bnd.clone(),
            value: proof.delta_gdn_eval,
        }],
        &proof.delta_gdn_pcs_proof,
        tr,
    )?;
    verify_pcs_claims(
        &proof.delta_mlp_pcs_root,
        PcsShape::new(bnd_vars, PcsParams::default_zk(1)),
        &[MleEvalClaim {
            point: z_bnd,
            value: proof.delta_mlp_eval,
        }],
        &proof.delta_mlp_pcs_proof,
        tr,
    )?;

    Ok(())
}
