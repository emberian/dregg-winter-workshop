// SPDX-License-Identifier: AGPL-3.0-or-later
//! LogUp-GKR range and table checks and the matrix-product sumchecks, verifier side.

#[allow(unused_imports)]
use super::absent::*;
#[allow(unused_imports)]
use super::ext4::*;
#[allow(unused_imports)]
use super::layer::*;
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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum GruenRoundExt4Msg {
    TwoPoint { q0: Ext4, q_inf: Ext4 },
    ZeroEqFallback { q0: Ext4, q_inf: Ext4, q1: Ext4 },
}

impl GruenRoundExt4Msg {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        match cur.read_u8()? {
            0 => Ok(Self::TwoPoint {
                q0: cur.read_ext4()?,
                q_inf: cur.read_ext4()?,
            }),
            1 => Ok(Self::ZeroEqFallback {
                q0: cur.read_ext4()?,
                q_inf: cur.read_ext4()?,
                q1: cur.read_ext4()?,
            }),
            tag => Err(format!("invalid GruenRoundExt4Msg tag {tag}")),
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GruenMode2Ext4Proof {
    pub claim: Ext4,
    pub mu_s: usize,
    pub kappa: usize,
    pub rounds: Vec<GruenRoundExt4Msg>,
    pub terminal_openings: (Ext4, Ext4),
}

impl GruenMode2Ext4Proof {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let claim = cur.read_ext4()?;
        let mu_s = cur.read_u8()? as usize;
        let kappa = cur.read_u8()? as usize;
        if mu_s + kappa == 0 || mu_s + kappa > 30 {
            return Err("invalid GruenMode2Ext4Proof dimensions".to_string());
        }
        let m = mu_s + kappa;
        let mut rounds = Vec::with_capacity(m);
        for _ in 0..m {
            rounds.push(GruenRoundExt4Msg::read_from(cur)?);
        }
        let open_a = cur.read_ext4()?;
        let open_b = cur.read_ext4()?;
        Ok(Self {
            claim,
            mu_s,
            kappa,
            rounds,
            terminal_openings: (open_a, open_b),
        })
    }
}

/// Fail-closed `124`-bit `Ext4` Mode-2 `Gruen` `EinSumcheck` verifier. Returns recovered `challenges` on success.
pub fn verify_gruen_einsum_mode2_ext4(
    expected_claim: Ext4,
    z_s: &[Ext4],
    proof: &GruenMode2Ext4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    let m = proof.mu_s + proof.kappa;
    if proof.claim != expected_claim {
        return Err("Gruen Mode-2 initial claim mismatch".to_string());
    }
    if z_s.len() != proof.mu_s || proof.rounds.len() != m {
        return Err("Gruen Mode-2 round/point length mismatch".to_string());
    }

    tr.absorb_ext4(b"gruen_claim", proof.claim);
    tr.absorb_ext4_slice(b"gruen_zs", z_s);

    let mut sigma = proof.claim;
    let mut challenges = Vec::with_capacity(m);

    for (i, &r) in z_s.iter().enumerate() {
        if r.is_zero() {
            match proof.rounds[i] {
                GruenRoundExt4Msg::ZeroEqFallback { q0, q_inf, q1 } => {
                    if q0 != sigma {
                        return Err(format!("Gruen ZeroEqFallback q0 != sigma at round {i}"));
                    }
                    tr.absorb_ext4(b"gruen_q0", q0);
                    tr.absorb_ext4(b"gruen_qinf", q_inf);
                    tr.absorb_ext4(b"gruen_q1_fb", q1);
                    let ch = tr.squeeze_ext4(b"gruen_ch_s", true);
                    challenges.push(ch);
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::TwoPoint { .. } => {
                    return Err(format!("expected ZeroEqFallback at round {i}"))
                }
            }
        } else {
            match proof.rounds[i] {
                GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                    tr.absorb_ext4(b"gruen_q0", q0);
                    tr.absorb_ext4(b"gruen_qinf", q_inf);
                    let ch = tr.squeeze_ext4(b"gruen_ch_s", true);
                    challenges.push(ch);
                    let r_inv = r.inv().ok_or_else(|| "nonzero r failed inv".to_string())?;
                    let l0_q0 = Ext4::ONE.sub(r).mul(q0);
                    let q1 = r_inv.mul(sigma.sub(l0_q0));
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                    return Err(format!("unexpected ZeroEqFallback at round {i}"))
                }
            }
        }
    }
    for (i, &round) in proof.rounds.iter().enumerate().skip(proof.mu_s) {
        match round {
            GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                tr.absorb_ext4(b"gruen_s_q0", q0);
                tr.absorb_ext4(b"gruen_s_qinf", q_inf);
                let ch = tr.squeeze_ext4(b"gruen_ch_k", true);
                challenges.push(ch);
                let q1 = sigma.sub(q0);
                sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
            }
            GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                return Err(format!("unexpected ZeroEqFallback in S phase round {i}"))
            }
        }
    }

    let (open_a, open_b) = proof.terminal_openings;
    tr.absorb_ext4(b"gruen_term_a", open_a);
    tr.absorb_ext4(b"gruen_term_b", open_b);

    if sigma != open_a.mul(open_b) {
        return Err("Gruen Mode-2 terminal sigma != open_a * open_b".to_string());
    }
    Ok(challenges)
}

/// Public multilinear extension of `1 - SLT(i, j) = [i <= j]` on `{0,1}^{log_c} × {0,1}^{log_c}`
/// (`O(C^2)` = `4,096` ops at `C = 64`, `0` witness access).
pub fn eval_upper_or_diag_indicator_mle(pt_i: &[Ext4], pt_j: &[Ext4]) -> Ext4 {
    assert_eq!(pt_i.len(), pt_j.len());
    let eq_i = build_eq_table_lsb_ext4(pt_i);
    let eq_j = build_eq_table_lsb_ext4(pt_j);
    let mut acc = Ext4::ZERO;
    for (i, &eq_iv) in eq_i.iter().enumerate() {
        let mut row_j = Ext4::ZERO;
        for &eq_jv in &eq_j[i..] {
            row_j = row_j.add(eq_jv);
        }
        acc = acc.add(eq_iv.mul(row_j));
    }
    acc
}

/// Verify `(1 - SLT) ⊙ L == 0` succinctly (`claim == 0` AND `open_a == eval_upper_or_diag_indicator_mle`).
/// Returns `(point_hij, claimed_l_eval)` to be discharged against `L`'s `SuccinctExt4Pcs` commitment.
pub fn verify_strict_lower_tri_ext4(
    log_h: usize,
    log_c: usize,
    proof: &GruenMode2Ext4Proof,
    tr: &mut CShakeTranscript,
) -> Result<(Vec<Ext4>, Ext4), String> {
    let m = log_h + 2 * log_c;
    if proof.mu_s != m || proof.kappa != 0 || !proof.claim.is_zero() {
        return Err("strict-lower-triangularity zerocheck requires claim == 0".to_string());
    }
    let z_s = tr.squeeze_ext4_vec(b"slt_zs", m, true);
    let chals = verify_gruen_einsum_mode2_ext4(Ext4::ZERO, &z_s, proof, tr)?;
    let expected_ind =
        eval_upper_or_diag_indicator_mle(&chals[log_h..log_h + log_c], &chals[log_h + log_c..]);
    if proof.terminal_openings.0 != expected_ind {
        return Err("strict-lower-triangularity public indicator evaluation mismatch".to_string());
    }
    Ok((chals, proof.terminal_openings.1))
}

/// Per-round degree-3 `{p(0), p(1), p(2), p(∞)}` message in `Ext4` GKR layer sumcheck.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicExt4RoundMsg {
    pub p0: Ext4,
    pub p1: Ext4,
    pub p2: Ext4,
    pub p_inf: Ext4,
}

impl CubicExt4RoundMsg {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        Ok(Self {
            p0: cur.read_ext4()?,
            p1: cur.read_ext4()?,
            p2: cur.read_ext4()?,
            p_inf: cur.read_ext4()?,
        })
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bDualLayerProof {
    pub rounds: Vec<CubicExt4RoundMsg>,
    pub p0_lo: Ext4,
    pub p0_hi: Ext4,
    pub q0_lo: Ext4,
    pub q0_hi: Ext4,
    pub p1_lo: Ext4,
    pub p1_hi: Ext4,
    pub q1_lo: Ext4,
    pub q1_hi: Ext4,
}

#[inline]
pub(super) fn squeeze_non_base_ext4_d1b(tr: &mut CShakeTranscript, label: &[u8]) -> Ext4 {
    loop {
        let c = tr.squeeze_ext4(label, true);
        if c.0[1] != 0 || c.0[2] != 0 || c.0[3] != 0 {
            return c;
        }
    }
}

/// Complete dual-pole (`~2^{-194}` LogUp collision bound) `Ext4` Helper-Free `D1b` LogUp-GKR proof
/// that all `2^m_wit` entries of `R_rem` lie in `[0, 2^m_tab)`, using `ProveKit v2` §3.2 prefix
/// subdomain lifting on the `2^m_tab` multiplicity commitment (`0` helper columns!) and checking
/// BOTH `root_P0 == 0` and `root_P1 == 0` simultaneously over one shared GKR walk (`1` `z_leaf`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bRangeExt4Proof {
    pub m_wit: usize,
    pub m_tab: usize,
    pub root_q: Ext4,
    pub root_q1: Ext4,
    pub layers: Vec<D1bDualLayerProof>,
    /// Terminal witness evaluation `R_rem_mle(z_leaf)` (verified against `R_rem`'s PCS).
    pub rem_leaf_eval: Ext4,
    /// Terminal multiplicity evaluation `mult_mle(z_leaf[..m_tab])` (verified against `mult`'s PCS).
    pub mult_leaf_eval: Ext4,
}

impl D1bRangeExt4Proof {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let m_wit = cur.read_u8()? as usize;
        let m_tab = cur.read_u8()? as usize;
        if m_wit == 0 || m_wit > 24 || m_tab == 0 || m_tab > m_wit {
            return Err("invalid D1bRangeExt4Proof dimensions".to_string());
        }
        let root_q = cur.read_ext4()?;
        let root_q1 = cur.read_ext4()?;
        let num_layers = cur.read_u32()? as usize;
        if num_layers != m_wit + 1 {
            return Err("D1b layer count mismatch".to_string());
        }
        let mut layers = Vec::with_capacity(num_layers);
        for _ in 0..num_layers {
            let n_rds = cur.read_u32()? as usize;
            if n_rds > m_wit {
                return Err("D1b round count overflow".to_string());
            }
            let mut rounds = Vec::with_capacity(n_rds);
            for _ in 0..n_rds {
                rounds.push(CubicExt4RoundMsg::read_from(cur)?);
            }
            layers.push(D1bDualLayerProof {
                rounds,
                p0_lo: cur.read_ext4()?,
                p0_hi: cur.read_ext4()?,
                q0_lo: cur.read_ext4()?,
                q0_hi: cur.read_ext4()?,
                p1_lo: cur.read_ext4()?,
                p1_hi: cur.read_ext4()?,
                q1_lo: cur.read_ext4()?,
                q1_hi: cur.read_ext4()?,
            });
        }
        let rem_leaf_eval = cur.read_ext4()?;
        let mult_leaf_eval = cur.read_ext4()?;
        Ok(Self {
            m_wit,
            m_tab,
            root_q,
            root_q1,
            layers,
            rem_leaf_eval,
            mult_leaf_eval,
        })
    }
}

pub(super) struct DualD1bLabels<'a> {
    root_q0: &'a [u8],
    root_q1: &'a [u8],
    eta1: &'a [u8],
    eta2: &'a [u8],
    eta3: &'a [u8],
    c: [&'a [u8]; 4],
    ch: &'a [u8],
    pq0: [&'a [u8]; 4],
    pq1: [&'a [u8]; 4],
    rbit: &'a [u8],
}

pub(super) fn verify_dual_fraction_trees_gkr(
    root_q0: Ext4,
    root_q1: Ext4,
    m_wit: usize,
    layers: &[D1bDualLayerProof],
    labels: &DualD1bLabels<'_>,
    tr: &mut CShakeTranscript,
) -> Result<(Vec<Ext4>, Ext4, Ext4, Ext4, Ext4), String> {
    if root_q0.is_zero() || root_q1.is_zero() {
        return Err("D1b root_q == 0 (denominator pole)".to_string());
    }
    if layers.len() != m_wit + 1 {
        return Err("D1b layer count mismatch".to_string());
    }
    tr.absorb_ext4(labels.root_q0, root_q0);
    tr.absorb_ext4(labels.root_q1, root_q1);

    let mut cur_pt: Vec<Ext4> = Vec::new();
    let mut cur_p0 = Ext4::ZERO;
    let mut cur_q0 = root_q0;
    let mut cur_p1 = Ext4::ZERO;
    let mut cur_q1 = root_q1;

    for (step, lyr) in layers.iter().enumerate() {
        if lyr.rounds.len() != step {
            return Err(format!("D1b step {step} round count mismatch"));
        }
        let eta1 = tr.squeeze_ext4(labels.eta1, true);
        let eta2 = tr.squeeze_ext4(labels.eta2, true);
        let eta3 = tr.squeeze_ext4(labels.eta3, true);
        let mut sigma = cur_p0
            .add(eta1.mul(cur_q0))
            .add(eta2.mul(cur_p1))
            .add(eta3.mul(cur_q1));
        let mut sum_chals = Vec::with_capacity(step);

        for (r_idx, msg) in lyr.rounds.iter().enumerate() {
            if msg.p0.add(msg.p1) != sigma {
                return Err(format!(
                    "D1b cubic sumcheck failed at step {step} round {r_idx}"
                ));
            }
            tr.absorb_ext4(labels.c[0], msg.p0);
            tr.absorb_ext4(labels.c[1], msg.p1);
            tr.absorb_ext4(labels.c[2], msg.p2);
            tr.absorb_ext4(labels.c[3], msg.p_inf);
            let ch = tr.squeeze_ext4(labels.ch, true);
            sum_chals.push(ch);
            sigma = eval_cubic_zero_one_two_inf_ext4(msg.p0, msg.p1, msg.p2, msg.p_inf, ch);
        }

        tr.absorb_ext4(labels.pq0[0], lyr.p0_lo);
        tr.absorb_ext4(labels.pq0[1], lyr.p0_hi);
        tr.absorb_ext4(labels.pq0[2], lyr.q0_lo);
        tr.absorb_ext4(labels.pq0[3], lyr.q0_hi);
        tr.absorb_ext4(labels.pq1[0], lyr.p1_lo);
        tr.absorb_ext4(labels.pq1[1], lyr.p1_hi);
        tr.absorb_ext4(labels.pq1[2], lyr.q1_lo);
        tr.absorb_ext4(labels.pq1[3], lyr.q1_hi);

        let eq_eval = eq_mle_ext4(&cur_pt, &sum_chals);
        let num0 = lyr.p0_lo.mul(lyr.q0_hi).add(lyr.p0_hi.mul(lyr.q0_lo));
        let den0 = lyr.q0_lo.mul(lyr.q0_hi);
        let num1 = lyr.p1_lo.mul(lyr.q1_hi).add(lyr.p1_hi.mul(lyr.q1_lo));
        let den1 = lyr.q1_lo.mul(lyr.q1_hi);
        let comb = num0
            .add(eta1.mul(den0))
            .add(eta2.mul(num1))
            .add(eta3.mul(den1));
        if sigma != eq_eval.mul(comb) {
            return Err(format!("D1b terminal layer check failed at step {step}"));
        }

        let r_bit = tr.squeeze_ext4(labels.rbit, true);
        cur_p0 = lyr.p0_lo.add(r_bit.mul(lyr.p0_hi.sub(lyr.p0_lo)));
        cur_q0 = lyr.q0_lo.add(r_bit.mul(lyr.q0_hi.sub(lyr.q0_lo)));
        cur_p1 = lyr.p1_lo.add(r_bit.mul(lyr.p1_hi.sub(lyr.p1_lo)));
        cur_q1 = lyr.q1_lo.add(r_bit.mul(lyr.q1_hi.sub(lyr.q1_lo)));

        let mut next_pt = Vec::with_capacity(step + 1);
        next_pt.push(r_bit);
        next_pt.extend_from_slice(&sum_chals);
        cur_pt = next_pt;
    }

    Ok((cur_pt, cur_p0, cur_q0, cur_p1, cur_q1))
}

pub(super) const RANGE_DUAL_LABELS: DualD1bLabels<'static> = DualD1bLabels {
    root_q0: b"d1b_root_q",
    root_q1: b"d1b_root_q1",
    eta1: b"d1b_eta1",
    eta2: b"d1b_eta2",
    eta3: b"d1b_eta3",
    c: [b"d1b_c0", b"d1b_c1", b"d1b_c2", b"d1b_cinf"],
    ch: b"d1b_ch",
    pq0: [b"d1b_p0lo", b"d1b_p0hi", b"d1b_q0lo", b"d1b_q0hi"],
    pq1: [b"d1b_p1lo", b"d1b_p1hi", b"d1b_q1lo", b"d1b_q1hi"],
    rbit: b"d1b_rbit",
};

pub(super) const PUB_DUAL_LABELS: DualD1bLabels<'static> = DualD1bLabels {
    root_q0: b"d1b_pub_root_q",
    root_q1: b"d1b_pub_root_q1",
    eta1: b"d1b_pub_eta1",
    eta2: b"d1b_pub_eta2",
    eta3: b"d1b_pub_eta3",
    c: [b"d1b_pub_c0", b"d1b_pub_c1", b"d1b_pub_c2", b"d1b_pub_cinf"],
    ch: b"d1b_pub_ch",
    pq0: [
        b"d1b_pub_p0lo",
        b"d1b_pub_p0hi",
        b"d1b_pub_q0lo",
        b"d1b_pub_q0hi",
    ],
    pq1: [
        b"d1b_pub_p1lo",
        b"d1b_pub_p1hi",
        b"d1b_pub_q1lo",
        b"d1b_pub_q1hi",
    ],
    rbit: b"d1b_pub_rbit",
};

/// Standalone dual-pole `D1b` LogUp-GKR verifier. Returns `z_leaf` (`m_wit` `Ext4` coords).
pub fn verify_d1b_range_ext4(
    proof: &D1bRangeExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    if proof.m_wit == 0 || proof.m_wit > 24 || proof.m_tab == 0 || proof.m_tab > proof.m_wit {
        return Err("invalid D1bRangeExt4Proof dimensions".to_string());
    }
    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_alpha1");
    let (cur_pt, cur_p0, cur_q0, cur_p1, cur_q1) = verify_dual_fraction_trees_gkr(
        proof.root_q,
        proof.root_q1,
        proof.m_wit,
        &proof.layers,
        &RANGE_DUAL_LABELS,
        tr,
    )?;

    tr.absorb_ext4(b"d1b_rem_eval", proof.rem_leaf_eval);
    tr.absorb_ext4(b"d1b_mult_eval", proof.mult_leaf_eval);

    let z_leaf = &cur_pt[..proof.m_wit];
    let z_side = cur_pt[proof.m_wit];

    let p_wit = Ext4::ONE;
    let mut subdomain_zero_prefix = Ext4::ONE;
    for &zb in &z_leaf[proof.m_tab..] {
        subdomain_zero_prefix = subdomain_zero_prefix.mul(Ext4::ONE.sub(zb));
    }
    let p_tab = subdomain_zero_prefix.mul(proof.mult_leaf_eval).neg();

    let mut iota_tab = Ext4::ZERO;
    for (bit, &zb) in z_leaf[..proof.m_tab].iter().enumerate() {
        iota_tab = iota_tab.add(zb.scale_bb(1u32 << bit));
    }

    let s0 = eq_lin_ext4(z_side, Ext4::ZERO);
    let s1 = eq_lin_ext4(z_side, Ext4::ONE);
    let expected_p = s0.mul(p_wit).add(s1.mul(p_tab));
    let expected_q0 = s0
        .mul(alpha0.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha0.sub(iota_tab)));
    let expected_q1 = s0
        .mul(alpha1.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha1.sub(iota_tab)));

    if cur_p0 != expected_p
        || cur_p1 != expected_p
        || cur_q0 != expected_q0
        || cur_q1 != expected_q1
    {
        return Err("D1b leaf witness/table equation mismatch".to_string());
    }

    Ok(z_leaf.to_vec())
}

pub fn verify_d1b_public_table_ext4(
    pub_table: &[u32],
    proof: &D1bRangeExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Vec<Ext4>, String> {
    if proof.m_wit == 0 || proof.m_wit > 24 || proof.m_tab == 0 || proof.m_tab > proof.m_wit {
        return Err("invalid D1bRangeExt4Proof dimensions".to_string());
    }
    if !pub_table.len().is_power_of_two() || pub_table.len() != (1usize << proof.m_tab) {
        return Err("public table size mismatch".to_string());
    }
    let alpha0 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha");
    let alpha1 = squeeze_non_base_ext4_d1b(tr, b"d1b_pub_alpha1");
    let (cur_pt, cur_p0, cur_q0, cur_p1, cur_q1) = verify_dual_fraction_trees_gkr(
        proof.root_q,
        proof.root_q1,
        proof.m_wit,
        &proof.layers,
        &PUB_DUAL_LABELS,
        tr,
    )?;

    tr.absorb_ext4(b"d1b_pub_wit_ev", proof.rem_leaf_eval);
    tr.absorb_ext4(b"d1b_pub_mult_ev", proof.mult_leaf_eval);

    let z_leaf = &cur_pt[..proof.m_wit];
    let z_side = cur_pt[proof.m_wit];
    let mut subdomain_zero_prefix = Ext4::ONE;
    for &zb in &z_leaf[proof.m_tab..] {
        subdomain_zero_prefix = subdomain_zero_prefix.mul(Ext4::ONE.sub(zb));
    }
    let p_tab = subdomain_zero_prefix.mul(proof.mult_leaf_eval).neg();
    let pub_tab_eval = mle_eval_bb_at_ext4(pub_table, &z_leaf[..proof.m_tab]);

    let s0 = eq_lin_ext4(z_side, Ext4::ZERO);
    let s1 = eq_lin_ext4(z_side, Ext4::ONE);
    let expected_p = s0.add(s1.mul(p_tab));
    let expected_q0 = s0
        .mul(alpha0.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha0.sub(pub_tab_eval)));
    let expected_q1 = s0
        .mul(alpha1.sub(proof.rem_leaf_eval))
        .add(s1.mul(alpha1.sub(pub_tab_eval)));
    if cur_p0 != expected_p
        || cur_p1 != expected_p
        || cur_q0 != expected_q0
        || cur_q1 != expected_q1
    {
        return Err("D1b public-table leaf check failed".to_string());
    }
    Ok(z_leaf.to_vec())
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CubicZeroTwoInfExt4Msg {
    pub p0: Ext4,
    pub p2: Ext4,
    pub p_inf: Ext4,
}

impl CubicZeroTwoInfExt4Msg {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        Ok(Self {
            p0: cur.read_ext4()?,
            p2: cur.read_ext4()?,
            p_inf: cur.read_ext4()?,
        })
    }
}

/// Complete `124`-bit `Ext4` transcript for `Y_raw[i, j] = sum_{k, b} X[i, k, b] · Q_e2m1[j, k, b] · S[j, k]`
/// (`b -> j -> k`, `l_0 = 5`, `0` multiplications on `Q_nibbles`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Mxfp4DelayedBjkExt4Proof {
    pub claim: Ext4,
    pub log_j: usize,
    pub log_k: usize,
    pub b_rounds: [[Ext4; 2]; 5],
    pub j_rounds: Vec<GruenRoundExt4Msg>,
    pub k_rounds: Vec<CubicZeroTwoInfExt4Msg>,
    /// Terminal evaluations `(X̂(r_i, c_b, c_k), Q̂(c_b, c_j, c_k), Ŝ(c_j, c_k))`.
    pub finals: (Ext4, Ext4, Ext4),
}

impl Mxfp4DelayedBjkExt4Proof {
    pub fn read_from(cur: &mut ByteCursor) -> Result<Self, String> {
        let claim = cur.read_ext4()?;
        let log_j = cur.read_u8()? as usize;
        let log_k = cur.read_u8()? as usize;
        if log_j == 0 || log_j > 20 || log_k == 0 || log_k > 16 {
            return Err("invalid Mxfp4DelayedBjkExt4Proof dimensions".to_string());
        }
        let mut b_rounds = [[Ext4::ZERO; 2]; 5];
        for br in &mut b_rounds {
            br[0] = cur.read_ext4()?;
            br[1] = cur.read_ext4()?;
        }
        let mut j_rounds = Vec::with_capacity(log_j);
        for _ in 0..log_j {
            j_rounds.push(GruenRoundExt4Msg::read_from(cur)?);
        }
        let mut k_rounds = Vec::with_capacity(log_k);
        for _ in 0..log_k {
            k_rounds.push(CubicZeroTwoInfExt4Msg::read_from(cur)?);
        }
        let fx = cur.read_ext4()?;
        let fq = cur.read_ext4()?;
        let fs = cur.read_ext4()?;
        Ok(Self {
            claim,
            log_j,
            log_k,
            b_rounds,
            j_rounds,
            k_rounds,
            finals: (fx, fq, fs),
        })
    }
}

pub struct Mxfp4SolvedChallenges {
    pub chals_b: [Ext4; 5],
    pub chals_j: Vec<Ext4>,
    pub chals_k: Vec<Ext4>,
}

/// Fail-closed `124`-bit `Ext4` verifier for `Mxfp4DelayedBjkExt4Proof`.
pub fn verify_mxfp4_delayed_bjk_horner_ext4(
    expected_claim: Ext4,
    r_j: &[Ext4],
    proof: &Mxfp4DelayedBjkExt4Proof,
    tr: &mut CShakeTranscript,
) -> Result<Mxfp4SolvedChallenges, String> {
    if proof.claim != expected_claim {
        return Err("MXFP4 delayed-bind claim mismatch".to_string());
    }
    if r_j.len() != proof.log_j
        || proof.j_rounds.len() != proof.log_j
        || proof.k_rounds.len() != proof.log_k
    {
        return Err("MXFP4 delayed-bind round length mismatch".to_string());
    }

    tr.absorb_ext4(b"mxfp4_claim", proof.claim);
    tr.absorb_ext4_slice(b"mxfp4_rj", r_j);

    let mut sigma = proof.claim;
    let mut chals_b = [Ext4::ZERO; 5];
    for (&[q0, q_inf], dst) in proof.b_rounds.iter().zip(chals_b.iter_mut()) {
        tr.absorb_ext4(b"mxfp4_b_q0", q0);
        tr.absorb_ext4(b"mxfp4_b_qinf", q_inf);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_b", true);
        *dst = ch;
        let q1 = sigma.sub(q0);
        sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
    }

    let mut chals_j = Vec::with_capacity(proof.log_j);
    for (u, (&r, &j_round)) in r_j.iter().zip(proof.j_rounds.iter()).enumerate() {
        if r.is_zero() {
            match j_round {
                GruenRoundExt4Msg::ZeroEqFallback { q0, q_inf, q1 } => {
                    if q0 != sigma {
                        return Err(format!("MXFP4 j-round {u} ZeroEqFallback q0 != sigma"));
                    }
                    tr.absorb_ext4(b"mxfp4_j_q0", q0);
                    tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
                    tr.absorb_ext4(b"mxfp4_j_q1fb", q1);
                    let ch = tr.squeeze_ext4(b"mxfp4_ch_j", true);
                    chals_j.push(ch);
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::TwoPoint { .. } => {
                    return Err(format!("MXFP4 j-round {u} expected ZeroEqFallback"))
                }
            }
        } else {
            match proof.j_rounds[u] {
                GruenRoundExt4Msg::TwoPoint { q0, q_inf } => {
                    tr.absorb_ext4(b"mxfp4_j_q0", q0);
                    tr.absorb_ext4(b"mxfp4_j_qinf", q_inf);
                    let ch = tr.squeeze_ext4(b"mxfp4_ch_j", true);
                    chals_j.push(ch);
                    let r_inv = r.inv().ok_or_else(|| "nonzero r failed inv".to_string())?;
                    let q1 = r_inv.mul(sigma.sub(Ext4::ONE.sub(r).mul(q0)));
                    sigma = eval_quad_zero_one_inf_ext4(q0, q1, q_inf, ch);
                }
                GruenRoundExt4Msg::ZeroEqFallback { .. } => {
                    return Err(format!("MXFP4 j-round {u} unexpected ZeroEqFallback"))
                }
            }
        }
    }

    let mut chals_k = Vec::with_capacity(proof.log_k);
    for msg in &proof.k_rounds {
        tr.absorb_ext4(b"mxfp4_k_p0", msg.p0);
        tr.absorb_ext4(b"mxfp4_k_p2", msg.p2);
        tr.absorb_ext4(b"mxfp4_k_pinf", msg.p_inf);
        let ch = tr.squeeze_ext4(b"mxfp4_ch_k", true);
        chals_k.push(ch);
        let p1 = sigma.sub(msg.p0);
        sigma = eval_cubic_zero_one_two_inf_ext4(msg.p0, p1, msg.p2, msg.p_inf, ch);
    }

    let (fx, fq, fs) = proof.finals;
    tr.absorb_ext4(b"mxfp4_fx", fx);
    tr.absorb_ext4(b"mxfp4_fq", fq);
    tr.absorb_ext4(b"mxfp4_fs", fs);

    if sigma != fx.mul(fq).mul(fs) {
        return Err("MXFP4 delayed-bind terminal sigma != fx * fq * fs".to_string());
    }

    Ok(Mxfp4SolvedChallenges {
        chals_b,
        chals_j,
        chals_k,
    })
}
