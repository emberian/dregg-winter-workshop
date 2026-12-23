// SPDX-License-Identifier: AGPL-3.0-or-later
//! The verifier halves of the lockstep LogUp-GKR batch, the lockstep blinded sumchecks and the
//! progressive WHIR openings (public weights and the four online matrices).

use crate::ext10::*;
use crate::field::{
    binv, bmul, bpow, pack_bb_31b, root_of_unity_bb, unpack_bb_31b, ByteCursor, SubtableMeta,
    G_PRIM, P_U32,
};
use crate::par::*;
use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::ops::{Add, Mul, Neg, Sub};

pub const ONLINE_S0_LEAF_DOM_50: &[u8] = b"QW35-24L-ONL-S0-LEAF50-V2";

pub const ONLINE_S0_NODE_DOM_50: &[u8] = b"QW35-24L-ONL-S0-NODE50-V2";

pub const ONLINE_FOLD_LEAF_DOM_50: &[u8] = b"QW35-24L-ONL-FOLD-LEAF50-V2";

pub const ONLINE_FOLD_NODE_DOM_50: &[u8] = b"QW35-24L-ONL-FOLD-NODE50-V2";

pub const PUB_W_S0_LEAF_DOM_50: &[u8] = b"QW35-24L-PUBW-S0-LEAF50-V2";

pub const PUB_W_S0_NODE_DOM_50: &[u8] = b"QW35-24L-PUBW-S0-NODE50-V2";

pub const PUB_W_FOLD_LEAF_DOM_50: &[u8] = b"QW35-24L-PUBW-FOLD-LEAF50-V2";

pub const PUB_W_FOLD_NODE_DOM_50: &[u8] = b"QW35-24L-PUBW-FOLD-NODE50-V2";

/// Canonical progressive WHIR schedule for `PublicWeightOpeningProof24L` (`w_0 = 22 -> w_final = 7`):
/// `(blowup, step_vars, num_queries)`.
pub const PUBLIC_WEIGHT_WHIR_STAGES: [(usize, usize, usize); 4] =
    [(4, 3, 276), (64, 4, 94), (256, 4, 70), (256, 4, 70)];

/// Canonical progressive WHIR schedule for `OnlineWhirBatchOpeningProofExt10` (`w_0 = 20 -> w_final = 7`):
/// `(blowup, step_vars, num_queries)`.
pub const ONLINE_WHIR_STAGES: [(usize, usize, usize); 4] =
    [(8, 4, 190), (64, 3, 94), (256, 3, 70), (256, 3, 70)];

/// Canonical BabyBear coset shift `\zeta_\nu = G_{PRIM}^{2^{26 - \nu}} mod P` for `log_n <= 26`
/// (`two_adicity = 27`, disjoint from `{0}` and aligned under squaring).
#[inline]
pub fn canonical_coset_shift_bb_26(log_n_pts: usize) -> u32 {
    assert!(log_n_pts <= 26);
    bpow(G_PRIM, 1u64 << (26 - log_n_pts))
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CosetLevelExt10 {
    pub log_n: usize,
    pub n_pts: usize,
    pub shift: u32,
    pub omega: u32,
}

impl CosetLevelExt10 {
    pub fn new(log_n: usize) -> Self {
        let n_pts = 1usize << log_n;
        Self {
            log_n,
            n_pts,
            shift: canonical_coset_shift_bb_26(log_n),
            omega: root_of_unity_bb(n_pts),
        }
    }

    pub fn fold(&self, kr: usize) -> Self {
        assert!(kr <= self.log_n);
        let b = 1u64 << kr;
        Self {
            log_n: self.log_n - kr,
            n_pts: self.n_pts >> kr,
            shift: bpow(self.shift, b),
            omega: bpow(self.omega, b),
        }
    }

    #[inline]
    pub fn point(&self, j: usize) -> u32 {
        bmul(self.shift, bpow(self.omega, j as u64))
    }

    #[inline]
    pub fn fiber_base_and_zeta(&self, kr: usize, f_idx: usize) -> (u32, u32) {
        let log_next = self.log_n - kr;
        let x0 = bmul(self.shift, bpow(self.omega, f_idx as u64));
        let zeta = bpow(self.omega, 1u64 << log_next);
        (x0, zeta)
    }
}

pub fn batch_invert_bb(xs: &[u32]) -> Vec<u32> {
    if xs.is_empty() {
        return Vec::new();
    }
    let mut prefs = Vec::with_capacity(xs.len());
    let mut acc = 1u32;
    for &x in xs {
        debug_assert_ne!(x, 0);
        prefs.push(acc);
        acc = bmul(acc, x);
    }
    let mut inv_acc = binv(acc).expect("non-zero coset points");
    let mut out = vec![0u32; xs.len()];
    for i in (0..xs.len()).rev() {
        out[i] = bmul(inv_acc, prefs[i]);
        inv_acc = bmul(inv_acc, xs[i]);
    }
    out
}

#[inline]
pub fn fold_fiber_ext10(
    fv: &[Ext10],
    kr: usize,
    x0_inv: u32,
    z_inv_pows: &[u32],
    b_inv: u32,
    eq_alpha: &[Ext10],
) -> Ext10 {
    let b_len = 1usize << kr;
    debug_assert_eq!(fv.len(), b_len);
    let mut buf = fv.to_vec();
    if kr > 0 {
        let shift = usize::BITS - (kr as u32);
        for i in 0..b_len {
            let rev = i.reverse_bits() >> shift;
            if i < rev {
                buf.swap(i, rev);
            }
        }
        let mut len = 2usize;
        while len <= b_len {
            let half = len / 2;
            let step = b_len / len;
            for st in (0..b_len).step_by(len) {
                for j in 0..half {
                    let u = buf[st + j];
                    let v = buf[st + j + half].scale_bb(z_inv_pows[j * step]);
                    buf[st + j] = u.add(v);
                    buf[st + j + half] = u.sub(v);
                }
            }
            len <<= 1;
        }
    }
    let mut acc = Ext10::ZERO;
    let mut sc = b_inv;
    for b in 0..b_len {
        acc = acc.add(eq_alpha[b].mul(buf[b].scale_bb(sc)));
        sc = bmul(sc, x0_inv);
    }
    acc
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct GMaskSpecExt10 {
    pub name: String,
    pub num_rounds: usize,
    pub deg: usize,
}

impl GMaskSpecExt10 {
    pub fn new(name: impl Into<String>, num_rounds: usize, deg: usize) -> Self {
        assert!(num_rounds >= 1 && deg >= 1);
        Self {
            name: name.into(),
            num_rounds,
            deg,
        }
    }
}

#[derive(Clone, Debug)]
pub struct SparseGMaskSlice {
    pub cap: usize,
    pub offset: usize,
    pub weights: Vec<Ext10>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlindedEinSumExt10Proof {
    pub gmask_sum: Ext10,
    pub rounds: Vec<[Ext10; 4]>,
}

impl BlindedEinSumExt10Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.rounds.len() as u8);
        let mut xs = Vec::with_capacity(1 + self.rounds.len() * 4);
        xs.push(self.gmask_sum);
        for r in &self.rounds {
            xs.extend_from_slice(r);
        }
        pack_ext10_slice(&xs, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_r = cur.read_u8()? as usize;
        if n_r == 0 || n_r > 30 {
            return Err("invalid BlindedEinSumExt10Proof round count".into());
        }
        let xs = unpack_ext10_slice(cur, 1 + n_r * 4)?;
        if xs.len() != 1 + n_r * 4 {
            return Err("BlindedEinSumExt10Proof Ext10 count mismatch".into());
        }
        let gmask_sum = xs[0];
        let mut rounds = Vec::with_capacity(n_r);
        for i in 0..n_r {
            let st = 1 + 4 * i;
            rounds.push([xs[st], xs[st + 1], xs[st + 2], xs[st + 3]]);
        }
        Ok(Self { gmask_sum, rounds })
    }
}

/// Replay the lockstep `BlindedEinSumExt10Proof` transcript on the verifier (`1 + max_m` interactive rounds),
/// returning `(rho_j, challenges_j)` for every proof `j`.
pub fn replay_lockstep_einsum_transcript_ext10(
    init_point_evals: &[Ext10],
    prfs: &[&BlindedEinSumExt10Proof],
    tr: &mut Ext10Transcript,
) -> Vec<(Ext10, Vec<Ext10>)> {
    let n_jobs = prfs.len();
    tr.absorb_ext10_slice(b"init_evs", init_point_evals);
    let gsums: Vec<Ext10> = prfs.iter().map(|p| p.gmask_sum).collect();
    tr.absorb_ext10_slice(b"gm_es_gsums", &gsums);
    let rhos = tr.squeeze_ext10_vec(b"gm_es_rhos", n_jobs, true);

    let max_m = prfs.iter().map(|p| p.rounds.len()).max().unwrap_or(0);
    let mut all_chs: Vec<Vec<Ext10>> = prfs
        .iter()
        .map(|p| Vec::with_capacity(p.rounds.len()))
        .collect();

    for round_idx in 0..max_m {
        let mut flat_absorb = Vec::with_capacity(n_jobs * 4);
        let mut active_indices = Vec::with_capacity(n_jobs);
        for (j_idx, p) in prfs.iter().enumerate() {
            if round_idx < p.rounds.len() {
                flat_absorb.extend_from_slice(&p.rounds[round_idx]);
                active_indices.push(j_idx);
            }
        }
        tr.absorb_ext10_slice(b"gm_es_rd_batch", &flat_absorb);
        let chs = tr.squeeze_ext10_vec(b"gm_es_ch_batch", active_indices.len(), true);
        for (&j_idx, &ch) in active_indices.iter().zip(chs.iter()) {
            all_chs[j_idx].push(ch);
        }
    }

    rhos.into_iter().zip(all_chs).collect()
}

/// Verify an individual `BlindedEinSumExt10Proof`'s round polynomials against `(unmasked_claim, rho, challenges)`.
pub fn verify_precomputed_einsum_ext10(
    unmasked_claim: Ext10,
    mu_s: usize,
    kappa: usize,
    z_s: &[Ext10],
    prf: &BlindedEinSumExt10Proof,
    rho: Ext10,
    challenges: &[Ext10],
) -> Result<Ext10, String> {
    let m = mu_s + kappa;
    if z_s.len() != mu_s || prf.rounds.len() != m || challenges.len() != m {
        return Err("BlindedEinSumExt10Proof dimension mismatch".into());
    }
    let mut running = unmasked_claim.add(rho.mul(prf.gmask_sum));
    for (i, (poly, &ch)) in prf.rounds.iter().zip(challenges.iter()).enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]).add(poly[3]);
        if p0.add(p1) != running {
            return Err(format!(
                "BlindedEinSumExt10Proof round {i} failed p(0)+p(1) == claim"
            ));
        }
        running = eval_poly_ext10(poly, ch);
    }
    Ok(running)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bLayerExt10Proof {
    /// Length `step`, each `[p(0), p(2), p(∞)]` (`p(1) = sigma - p(0)` reconstructed by verifier).
    pub rounds: Vec<[Ext10; 3]>,
    pub p_lo: Ext10,
    pub p_hi: Ext10,
    pub q_lo: Ext10,
    pub q_hi: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct D1bRangeExt10Proof {
    pub m_wit: usize,
    pub m_tab: usize,
    pub root_q: Ext10,
    pub layers: Vec<D1bLayerExt10Proof>,
    pub rem_leaf_eval: Ext10,
    pub mult_leaf_eval: Ext10,
}

impl D1bRangeExt10Proof {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.m_wit as u8);
        out.push(self.m_tab as u8);
        let n_rounds_total: usize = self.layers.iter().map(|l| l.rounds.len()).sum();
        let mut scalars = Vec::with_capacity(3 + self.layers.len() * 4 + n_rounds_total * 3);
        scalars.push(self.root_q);
        scalars.push(self.rem_leaf_eval);
        scalars.push(self.mult_leaf_eval);
        for lyr in &self.layers {
            scalars.push(lyr.p_lo);
            scalars.push(lyr.p_hi);
            scalars.push(lyr.q_lo);
            scalars.push(lyr.q_hi);
            for r in &lyr.rounds {
                scalars.extend_from_slice(r);
            }
        }
        pack_ext10_slice(&scalars, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let m_wit = cur.read_u8()? as usize;
        let m_tab = cur.read_u8()? as usize;
        if m_wit == 0 || m_wit > 26 || m_tab == 0 || m_tab > m_wit {
            return Err("invalid D1bRangeExt10Proof dimensions".into());
        }
        let n_layers = m_wit + 1;
        let n_rounds_total = m_wit * (m_wit + 1) / 2;
        let expected_len = 3 + n_layers * 4 + n_rounds_total * 3;
        let scalars = unpack_ext10_slice(cur, expected_len)?;
        if scalars.len() != expected_len {
            return Err("D1bRangeExt10Proof scalar count mismatch".into());
        }
        let root_q = scalars[0];
        let rem_leaf_eval = scalars[1];
        let mult_leaf_eval = scalars[2];
        let mut pos = 3usize;
        let mut layers = Vec::with_capacity(n_layers);
        for step in 0..=m_wit {
            let p_lo = scalars[pos];
            let p_hi = scalars[pos + 1];
            let q_lo = scalars[pos + 2];
            let q_hi = scalars[pos + 3];
            pos += 4;
            let mut rounds = Vec::with_capacity(step);
            for _ in 0..step {
                rounds.push([scalars[pos], scalars[pos + 1], scalars[pos + 2]]);
                pos += 3;
            }
            layers.push(D1bLayerExt10Proof {
                rounds,
                p_lo,
                p_hi,
                q_lo,
                q_hi,
            });
        }
        debug_assert_eq!(pos, expected_len);
        Ok(Self {
            m_wit,
            m_tab,
            root_q,
            layers,
            rem_leaf_eval,
            mult_leaf_eval,
        })
    }
}

pub enum D1bVerifierSpec<'a> {
    Range {
        m_wit: usize,
        m_tab: usize,
    },
    TuplePublic {
        m_wit: usize,
        m_tab: usize,
        pub_cols: Vec<&'a [u32]>,
    },
}

/// Verify all `D1bRangeExt10Proof`s in lockstep, returning `(tup_betas, z_leaves)`.
pub fn verify_d1b_lockstep_batch_ext10(
    specs: &[D1bVerifierSpec<'_>],
    proofs: &[&D1bRangeExt10Proof],
    tr: &mut Ext10Transcript,
) -> Result<(Vec<Ext10>, Vec<Vec<Ext10>>), String> {
    let n_trees = specs.len();
    if n_trees == 0 || proofs.len() != n_trees {
        return Err("D1b batch count mismatch".into());
    }
    for (sp, prf) in specs.iter().zip(proofs.iter()) {
        let (ew, et, is_tup) = match sp {
            D1bVerifierSpec::Range { m_wit, m_tab } => (*m_wit, *m_tab, false),
            D1bVerifierSpec::TuplePublic {
                m_wit,
                m_tab,
                pub_cols,
            } => {
                let tab_len = 1usize << *m_tab;
                if pub_cols.is_empty()
                    || pub_cols
                        .iter()
                        .any(|c| c.len() != tab_len || c.iter().any(|&v| v >= P_U32))
                {
                    return Err("tuple public table size or canonicality mismatch".into());
                }
                (*m_wit, *m_tab, true)
            }
        };
        if prf.m_wit != ew || prf.m_tab != et || prf.layers.len() != ew + 1 {
            return Err("D1b dimension or layer count mismatch".into());
        }
        if prf.root_q.is_zero() {
            return Err(if is_tup {
                "D1b tuple root_q == 0".into()
            } else {
                "D1b root_q == 0".into()
            });
        }
        for (s, lyr) in prf.layers.iter().enumerate() {
            if lyr.rounds.len() != s {
                return Err("D1b round count mismatch".into());
            }
        }
    }

    let mut tup_betas = Vec::new();
    let mut task_beta = Vec::with_capacity(n_trees);
    let mut alphas = Vec::with_capacity(n_trees);
    for (idx, sp) in specs.iter().enumerate() {
        let lbl_b = format!("d1b_b_{idx}");
        let lbl_a = format!("d1b_a_{idx}");
        if matches!(sp, D1bVerifierSpec::TuplePublic { .. }) {
            let b = tr.squeeze_ext10(lbl_b.as_bytes(), true);
            tup_betas.push(b);
            task_beta.push(Some(b));
        } else {
            task_beta.push(None);
        }
        alphas.push(tr.squeeze_non_base_ext10(lbl_a.as_bytes()));
    }

    let root_qs: Vec<Ext10> = proofs.iter().map(|p| p.root_q).collect();
    tr.absorb_ext10_slice(b"d1b_roots_q", &root_qs);

    let max_m = proofs.iter().map(|p| p.m_wit).max().unwrap();
    let mut cur_pts: Vec<Vec<Ext10>> = vec![Vec::new(); n_trees];
    let mut cur_ps = vec![Ext10::ZERO; n_trees];
    let mut cur_qs = root_qs;
    let mut cur_etas = tr.squeeze_ext10_vec(b"d1b_etas_s0", n_trees, true);

    for step in 0..=max_m {
        let active: Vec<usize> = (0..n_trees).filter(|&i| step <= proofs[i].m_wit).collect();
        let mut sigmas: Vec<Ext10> = active
            .iter()
            .enumerate()
            .map(|(a_pos, &t_idx)| cur_ps[t_idx].add(cur_etas[a_pos].mul(cur_qs[t_idx])))
            .collect();
        let mut sum_chals: Vec<Vec<Ext10>> = vec![Vec::with_capacity(step); active.len()];

        for r in 0..step {
            let mut flat = Vec::with_capacity(active.len() * 3);
            for &t_idx in &active {
                flat.extend_from_slice(&proofs[t_idx].layers[step].rounds[r]);
            }
            tr.absorb_ext10_slice(b"d1b_cubic", &flat);
            let chs = tr.squeeze_ext10_vec(b"d1b_ch", active.len(), true);
            for (a_pos, (&t_idx, &ch)) in active.iter().zip(chs.iter()).enumerate() {
                let [p0, p2, p_inf] = proofs[t_idx].layers[step].rounds[r];
                let p1 = sigmas[a_pos].sub(p0);
                sigmas[a_pos] = eval_cubic_zero_one_two_inf_ext10(p0, p1, p2, p_inf, ch);
                sum_chals[a_pos].push(ch);
            }
        }

        let mut flat_pq = Vec::with_capacity(active.len() * 4);
        for &t_idx in &active {
            let lyr = &proofs[t_idx].layers[step];
            flat_pq.extend_from_slice(&[lyr.p_lo, lyr.p_hi, lyr.q_lo, lyr.q_hi]);
        }
        tr.absorb_ext10_slice(b"d1b_pq", &flat_pq);

        for (a_pos, &t_idx) in active.iter().enumerate() {
            let lyr = &proofs[t_idx].layers[step];
            let eq_ev = eq_mle_ext10(&cur_pts[t_idx], &sum_chals[a_pos]);
            let num_v = lyr.p_lo.mul(lyr.q_hi).add(lyr.p_hi.mul(lyr.q_lo));
            let den_v = lyr.q_lo.mul(lyr.q_hi);
            if sigmas[a_pos] != eq_ev.mul(num_v.add(cur_etas[a_pos].mul(den_v))) {
                return Err(match specs[t_idx] {
                    D1bVerifierSpec::TuplePublic { .. } => {
                        "D1b tuple terminal layer check failed".into()
                    }
                    D1bVerifierSpec::Range { .. } => {
                        format!("D1b terminal layer check failed at step {step}")
                    }
                });
            }
        }

        let rbits = tr.squeeze_ext10_vec(b"d1b_rbits", active.len(), true);
        let next_active_cnt = (0..n_trees).filter(|&i| step < proofs[i].m_wit).count();
        cur_etas = if next_active_cnt > 0 {
            tr.squeeze_ext10_vec(b"d1b_etas_next", next_active_cnt, true)
        } else {
            Vec::new()
        };

        for (a_pos, (&t_idx, &rb)) in active.iter().zip(rbits.iter()).enumerate() {
            let lyr = &proofs[t_idx].layers[step];
            cur_ps[t_idx] = lyr.p_lo.add(rb.mul(lyr.p_hi.sub(lyr.p_lo)));
            cur_qs[t_idx] = lyr.q_lo.add(rb.mul(lyr.q_hi.sub(lyr.q_lo)));
            let mut next_pt = Vec::with_capacity(step + 1);
            next_pt.push(rb);
            next_pt.extend_from_slice(&sum_chals[a_pos]);
            cur_pts[t_idx] = next_pt;
        }
    }

    let mut flat_leaves = Vec::with_capacity(n_trees * 2);
    for prf in proofs {
        flat_leaves.push(prf.rem_leaf_eval);
        flat_leaves.push(prf.mult_leaf_eval);
    }
    tr.absorb_ext10_slice(b"d1b_leaf_evs", &flat_leaves);

    let z_leaves_res: Result<Vec<Vec<Ext10>>, String> = (0..n_trees)
        .into_par_iter()
        .map(|idx| {
            let sp = &specs[idx];
            let prf = proofs[idx];
            let z_leaf = &cur_pts[idx][..prf.m_wit];
            let z_side = cur_pts[idx][prf.m_wit];
            let mut sub_zero = Ext10::ONE;
            for &zb in &z_leaf[prf.m_tab..] {
                sub_zero = sub_zero.mul(Ext10::ONE.sub(zb));
            }
            let p_tab = sub_zero.mul(prf.mult_leaf_eval).neg();
            let tab_ev = match sp {
                D1bVerifierSpec::Range { m_tab, .. } => {
                    let mut iota = Ext10::ZERO;
                    for (bit, &zb) in z_leaf[..*m_tab].iter().enumerate() {
                        iota = iota.add(zb.scale_bb(1u32 << bit));
                    }
                    iota
                }
                D1bVerifierSpec::TuplePublic {
                    m_tab, pub_cols, ..
                } => {
                    let eq_tab = build_eq_table_lsb_ext10(&z_leaf[..*m_tab]);
                    let beta = task_beta[idx].unwrap();
                    let mut bp = Ext10::ONE;
                    let mut pev = Ext10::ZERO;
                    for col in pub_cols {
                        let ce = dot_ext10_bb(&eq_tab, col);
                        pev = pev.add(bp.mul(ce));
                        bp = bp.mul(beta);
                    }
                    pev
                }
            };
            let q_wit = alphas[idx].sub(prf.rem_leaf_eval);
            let q_tab = alphas[idx].sub(tab_ev);
            let exp_p =
                eq_lin_ext10(z_side, Ext10::ZERO).add(eq_lin_ext10(z_side, Ext10::ONE).mul(p_tab));
            let exp_q = eq_lin_ext10(z_side, Ext10::ZERO)
                .mul(q_wit)
                .add(eq_lin_ext10(z_side, Ext10::ONE).mul(q_tab));
            if cur_ps[idx] != exp_p || cur_qs[idx] != exp_q {
                return Err("D1b leaf consistency check failed".into());
            }
            Ok(z_leaf.to_vec())
        })
        .collect();
    let z_leaves = z_leaves_res?;

    Ok((tup_betas, z_leaves))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirCascadeLevelProofExt10 {
    pub tree_nonce: [u8; 32],
    pub root: Digest400,
    pub ood_evals: [Ext10; 2],
    pub lockstep_sc: Vec<[Ext10; 3]>,
    pub opened_fibers: Vec<Ext10>,
    pub multiproof: MerkleMultiProof50,
}

impl WhirCascadeLevelProofExt10 {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.tree_nonce);
        out.extend_from_slice(&self.root);
        out.push(self.lockstep_sc.len() as u8);
        let mut lhdr = Vec::with_capacity(2 + self.lockstep_sc.len() * 3);
        lhdr.extend_from_slice(&self.ood_evals);
        for r in &self.lockstep_sc {
            lhdr.extend_from_slice(r);
        }
        pack_ext10_slice(&lhdr, out);
        pack_ext10_slice(&self.opened_fibers, out);
        self.multiproof.write_to(out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let tree_nonce = cur.read_arr32()?;
        let root = read_digest50(cur)?;
        let n_lsc = cur.read_u8()? as usize;
        if n_lsc == 0 || n_lsc > 6 {
            return Err("invalid WhirCascadeLevelProofExt10 lockstep_sc len".into());
        }
        let lhdr = unpack_ext10_slice(cur, 2 + n_lsc * 3)?;
        if lhdr.len() != 2 + n_lsc * 3 {
            return Err("WhirCascadeLevelProofExt10 lhdr len mismatch".into());
        }
        let ood_evals = [lhdr[0], lhdr[1]];
        let lockstep_sc = (0..n_lsc)
            .map(|i| [lhdr[2 + 3 * i], lhdr[2 + 3 * i + 1], lhdr[2 + 3 * i + 2]])
            .collect();
        let opened_fibers = unpack_ext10_slice(cur, 1 << 16)?;
        let multiproof = MerkleMultiProof50::read_from(cur)?;
        Ok(Self {
            tree_nonce,
            root,
            ood_evals,
            lockstep_sc,
            opened_fibers,
            multiproof,
        })
    }
}

#[inline]
fn hash_fold_fiber_cshake50(
    leaf_dom: &[u8],
    tree_nonce: &[u8; 32],
    stage: usize,
    f_idx: usize,
    vals: &[Ext10],
) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 5 + vals.len() * 40);
    buf.extend_from_slice(tree_nonce);
    buf.push(stage as u8);
    buf.extend_from_slice(&(f_idx as u32).to_le_bytes());
    for v in vals {
        buf.extend_from_slice(&v.to_bytes());
    }
    cshake256_50(leaf_dom, &buf)
}

/// Squeeze `count` distinct sorted fiber indices in `[0, n_fibers)` AND `count` uniform sub-positions
/// in `[0, 1 << k0)` from a single transcript label (`1` oracle call).
pub fn squeeze_stage0_fibers_and_subs(
    tr: &mut Ext10Transcript,
    label: &[u8],
    n_fibers: usize,
    k0: usize,
    count: usize,
) -> (Vec<usize>, Vec<usize>) {
    let f_indices = tr.squeeze_distinct_indices(label, n_fibers, count);
    let sub_mask = (1usize << k0) - 1;
    let sub_lbl = [label, b"_sub"].concat();
    let sub_raw = tr.squeeze_ext10_vec(&sub_lbl, count.div_ceil(10), false);
    let mut subs = Vec::with_capacity(count);
    for x in &sub_raw {
        for &limb in &x.0 {
            if subs.len() < count {
                subs.push((limb as usize) & sub_mask);
            }
        }
    }
    (f_indices, subs)
}

pub struct ProgressiveCascadeDomains<'a> {
    pub leaf_dom: &'a [u8],
    pub node_dom: &'a [u8],
}

/// Shared verifier for progressive shift-batched WHIR cascade (`0` large NTTs).
/// Returns total Merkle hashes evaluated (`leaf_hashes + internal_hashes`) across the cascade + Stage 0.
#[allow(clippy::too_many_arguments)]
pub fn verify_progressive_whir_cascade<F>(
    f0_at_zeta: Ext10,
    zeta: &[Ext10],
    stages: &[(usize, usize, usize)],
    doms: ProgressiveCascadeDomains<'_>,
    cascade_levels: &[WhirCascadeLevelProofExt10],
    final_poly: &[Ext10],
    mut verify_s0_cb: F,
    tr: &mut Ext10Transcript,
) -> Result<usize, String>
where
    F: FnMut(&[usize], &mut Ext10Transcript) -> Result<(BTreeMap<usize, Ext10>, usize), String>,
{
    let w0_bits = zeta.len();
    if cascade_levels.len() != stages.len() {
        return Err("WHIR cascade level count mismatch".into());
    }
    let tot_k: usize = stages.iter().map(|s| s.1).sum();
    let w_final = 1usize << (w0_bits - tot_k);
    if final_poly.len() != w_final {
        return Err("WHIR final_poly length mismatch".into());
    }

    let mut merkle_hashes = 0usize;
    let mut lsc_running = f0_at_zeta;
    let mut ood_records: Vec<(usize, Ext10, Ext10, Ext10, Ext10)> =
        Vec::with_capacity(stages.len());
    let mut shift_records: Vec<(usize, Vec<u32>, Ext10)> = Vec::with_capacity(stages.len());
    let mut stage_alphas: Vec<Vec<Ext10>> = Vec::with_capacity(stages.len());
    let mut stage_levels: Vec<CosetLevelExt10> = Vec::with_capacity(stages.len());
    let mut all_alphas: Vec<Ext10> = Vec::with_capacity(tot_k);
    let mut rem_vars = w0_bits;

    let verify_and_fold_stage_fibers = |r_prev: usize,
                                        cl_prev: &WhirCascadeLevelProofExt10,
                                        lvl_prev: &CosetLevelExt10,
                                        kr_prev: usize,
                                        alphas_prev: &[Ext10],
                                        f_indices: &[usize],
                                        s0_check: Option<(&[usize], &BTreeMap<usize, Ext10>)>|
     -> Result<(Vec<u32>, Vec<Ext10>, usize), String> {
        let b_len = 1usize << kr_prev;
        let n_fibers = lvl_prev.n_pts >> kr_prev;
        if cl_prev.opened_fibers.len() != f_indices.len() * b_len {
            return Err(format!(
                "WHIR cascade stage {r_prev} opened_fibers len mismatch"
            ));
        }
        let f_hashes: Vec<Digest400> = (0..f_indices.len())
            .into_par_iter()
            .map(|ui| {
                let fv = &cl_prev.opened_fibers[ui * b_len..(ui + 1) * b_len];
                hash_fold_fiber_cshake50(
                    doms.leaf_dom,
                    &cl_prev.tree_nonce,
                    r_prev,
                    f_indices[ui],
                    fv,
                )
            })
            .collect();
        let int_h = cl_prev
            .multiproof
            .verify_counted(
                doms.node_dom,
                &cl_prev.tree_nonce,
                &cl_prev.root,
                n_fibers,
                f_indices,
                &f_hashes,
            )
            .ok_or_else(|| format!("WHIR cascade stage {r_prev} Merkle multiproof failed"))?;

        if let Some((subs, s0_map)) = s0_check {
            for (ui, (&f_idx, &sub_p)) in f_indices.iter().zip(subs.iter()).enumerate() {
                let col_idx = f_idx + sub_p * n_fibers;
                let want = s0_map[&col_idx];
                if cl_prev.opened_fibers[ui * b_len + sub_p] != want {
                    return Err("WHIR Stage-0 column-to-CommitF0 consistency failed".into());
                }
            }
        }

        let b_inv = binv(b_len as u32).unwrap();
        let (_, zeta_r) = lvl_prev.fiber_base_and_zeta(kr_prev, 0);
        let zeta_inv = bpow(zeta_r, (b_len - 1) as u64);
        let mut z_inv_pows = Vec::with_capacity((b_len / 2).max(1));
        let mut cz = 1u32;
        for _ in 0..(b_len / 2).max(1) {
            z_inv_pows.push(cz);
            cz = bmul(cz, zeta_inv);
        }
        let x0s: Vec<u32> = f_indices
            .iter()
            .map(|&f_idx| lvl_prev.fiber_base_and_zeta(kr_prev, f_idx).0)
            .collect();
        let x0_invs = batch_invert_bb(&x0s);
        let eq_alpha = build_eq_table_lsb_ext10(alphas_prev);

        let folded_vals: Vec<Ext10> = (0..f_indices.len())
            .into_par_iter()
            .map(|ui| {
                let fv = &cl_prev.opened_fibers[ui * b_len..(ui + 1) * b_len];
                fold_fiber_ext10(fv, kr_prev, x0_invs[ui], &z_inv_pows, b_inv, &eq_alpha)
            })
            .collect();
        let folded_lvl = lvl_prev.fold(kr_prev);
        let y_pts: Vec<u32> = f_indices
            .iter()
            .map(|&f_idx| folded_lvl.point(f_idx))
            .collect();
        Ok((y_pts, folded_vals, f_indices.len() + int_h))
    };

    for (r, &(blow, kr, _)) in stages.iter().enumerate() {
        let cl = &cascade_levels[r];
        if cl.lockstep_sc.len() != kr {
            return Err("WHIR lockstep_sc len mismatch".into());
        }
        let log_n = rem_vars + (blow.trailing_zeros() as usize);
        let lvl = CosetLevelExt10::new(log_n);
        stage_levels.push(lvl);

        tr.absorb_nonce32(b"whir_fnonce", &cl.tree_nonce);
        tr.absorb_digest50(b"whir_froot", &cl.root);

        let (prev_shift_pair, z0, z1) = if r >= 1 {
            let (_, kr_prev, t_prev) = stages[r - 1];
            let lvl_prev = &stage_levels[r - 1];
            let prev_n_fib = lvl_prev.n_pts >> kr_prev;
            let cl_prev = &cascade_levels[r - 1];
            let (y_pts, folded_vals, h_cnt, z0, z1) = if r == 1 {
                let (fi, subs) =
                    squeeze_stage0_fibers_and_subs(tr, b"whir_q_s0", prev_n_fib, kr_prev, t_prev);
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                let mut s0_cols: Vec<usize> = fi
                    .iter()
                    .zip(subs.iter())
                    .map(|(&f, &s)| f + s * prev_n_fib)
                    .collect();
                s0_cols.sort_unstable();
                let (s0_map, s0_h) = verify_s0_cb(&s0_cols, tr)?;
                let (yp, fv, fh) = verify_and_fold_stage_fibers(
                    0,
                    cl_prev,
                    lvl_prev,
                    kr_prev,
                    &stage_alphas[0],
                    &fi,
                    Some((&subs, &s0_map)),
                )?;
                (yp, fv, s0_h + fh, z0, z1)
            } else {
                let fi = tr.squeeze_distinct_indices(b"whir_q_st", prev_n_fib, t_prev);
                let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
                let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
                let (yp, fv, fh) = verify_and_fold_stage_fibers(
                    r - 1,
                    cl_prev,
                    lvl_prev,
                    kr_prev,
                    &stage_alphas[r - 1],
                    &fi,
                    None,
                )?;
                (yp, fv, fh, z0, z1)
            };
            merkle_hashes += h_cnt;
            tr.absorb_ext10_slice(b"whir_f_open", &cl_prev.opened_fibers);
            (Some((y_pts, folded_vals)), z0, z1)
        } else {
            let z0 = tr.squeeze_non_base_ext10(b"whir_z0");
            let z1 = tr.squeeze_non_base_ext10(b"whir_z1");
            (None, z0, z1)
        };

        tr.absorb_ext10(b"whir_o0", cl.ood_evals[0]);
        tr.absorb_ext10(b"whir_o1", cl.ood_evals[1]);

        let tau_shift = if prev_shift_pair.is_some() {
            Some(tr.squeeze_ext10(b"whir_tau_sh", true))
        } else {
            None
        };
        let t0 = tr.squeeze_ext10(b"whir_t0", true);
        let t1 = tr.squeeze_ext10(b"whir_t1", true);

        let a_off = all_alphas.len();
        if let (Some((y_pts, folded_vals)), Some(t_sh)) = (prev_shift_pair, tau_shift) {
            let mut tp = t_sh;
            for &fv in &folded_vals {
                lsc_running = lsc_running.add(tp.mul(fv));
                tp = tp.mul(t_sh);
            }
            shift_records.push((a_off, y_pts, t_sh));
        }
        ood_records.push((a_off, z0, t0, z1, t1));
        lsc_running = lsc_running
            .add(t0.mul(cl.ood_evals[0]))
            .add(t1.mul(cl.ood_evals[1]));

        let mut ar = Vec::with_capacity(kr);
        for (st_i, poly) in cl.lockstep_sc.iter().enumerate() {
            let p0 = poly[0];
            let p1 = poly[0].add(poly[1]).add(poly[2]);
            if p0.add(p1) != lsc_running {
                return Err(format!(
                    "WHIR lockstep sumcheck failed at r={r} step={st_i}"
                ));
            }
            tr.absorb_ext10_slice(b"whir_lsc", poly);
            let alpha = tr.squeeze_ext10(b"whir_alpha", true);
            ar.push(alpha);
            all_alphas.push(alpha);
            lsc_running = eval_poly_ext10(poly, alpha);
        }
        stage_alphas.push(ar);
        rem_vars -= kr;
    }

    tr.absorb_ext10_slice(b"whir_fpoly", final_poly);

    // Check accumulated `lsc_running` against `final_poly` (`len = 128`):
    let mut fin_weights = vec![Ext10::ZERO; w_final];
    let eq_pref = eq_mle_ext10(&zeta[..tot_k], &all_alphas);
    let eq_rem = build_eq_table_lsb_ext10(&zeta[tot_k..]);
    for q in 0..w_final {
        fin_weights[q] = fin_weights[q].add(eq_pref.mul(eq_rem[q]));
    }
    for &(a_off, z0, t0, z1, t1) in &ood_records {
        for (z_ood, tau) in [(z0, t0), (z1, t1)] {
            let mut z_pow = z_ood;
            let mut pref = tau;
            for &ab in &all_alphas[a_off..] {
                pref = pref.mul(Ext10::ONE.sub(ab).add(ab.mul(z_pow)));
                z_pow = z_pow.sq();
            }
            let mut cur = pref;
            for fw in &mut fin_weights {
                *fw = fw.add(cur);
                cur = cur.mul(z_pow);
            }
        }
    }
    for &(a_off, ref y_pts, t_sh) in &shift_records {
        let mut tp = t_sh;
        for &y_bb in y_pts {
            let mut y_pow = y_bb;
            let mut pref = tp;
            for &ab in &all_alphas[a_off..] {
                pref = pref.mul(Ext10::ONE.sub(ab).add(ab.scale_bb(y_pow)));
                y_pow = bmul(y_pow, y_pow);
            }
            let mut cur = pref;
            for fw in &mut fin_weights {
                *fw = fw.add(cur);
                cur = cur.scale_bb(y_pow);
            }
            tp = tp.mul(t_sh);
        }
    }
    let want_lsc = fin_weights
        .iter()
        .zip(final_poly.iter())
        .fold(Ext10::ZERO, |acc, (&w, &f)| acc.add(w.mul(f)));
    if lsc_running != want_lsc {
        return Err("WHIR terminal lockstep check against final_poly failed".into());
    }

    // Verify last cascade stage's shift queries directly against `final_poly`.
    {
        let r_last = stages.len() - 1;
        let (_, kr_last, t_last) = stages[r_last];
        let lvl_last = &stage_levels[r_last];
        let last_n_fib = lvl_last.n_pts >> kr_last;
        let fi = tr.squeeze_distinct_indices(b"whir_q_fin", last_n_fib, t_last);
        let (y_pts, folded_vals, h_fin) = verify_and_fold_stage_fibers(
            r_last,
            &cascade_levels[r_last],
            lvl_last,
            kr_last,
            &stage_alphas[r_last],
            &fi,
            None,
        )?;
        merkle_hashes += h_fin;
        for (&y_bb, &fv) in y_pts.iter().zip(folded_vals.iter()) {
            if fv != eval_poly_ext10_at_bb(final_poly, y_bb) {
                return Err("WHIR final_poly point evaluation mismatch".into());
            }
        }
    }

    Ok(merkle_hashes)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirExt10MatrixShape {
    pub mr: usize,
    pub mc: usize,
    pub rd: usize,
    pub usable_rows: usize,
    pub c: usize,
    pub w0: usize,
    pub blow: usize,
    pub n0: usize,
    pub r_total: usize,
    pub subtables: Vec<SubtableMeta>,
}

impl WhirExt10MatrixShape {
    pub fn new_zk_mc19(m_vars_list: &[usize]) -> Self {
        let mut indexed: Vec<(usize, usize)> = m_vars_list.iter().copied().enumerate().collect();
        indexed.sort_by(|a, b| b.1.cmp(&a.1).then_with(|| a.0.cmp(&b.0)));
        let mut offset = 0usize;
        let mut by_orig = vec![
            SubtableMeta {
                id: 0,
                m_vars: 0,
                base_cell: 0,
            };
            m_vars_list.len()
        ];
        for (orig_id, m_v) in indexed {
            assert_eq!(offset & ((1usize << m_v) - 1), 0);
            by_orig[orig_id] = SubtableMeta {
                id: orig_id,
                m_vars: m_v,
                base_cell: offset,
            };
            offset += 1usize << m_v;
        }
        let mc = 19usize;
        let c = 1usize << mc; // 524,288
        let w0 = 2 * c; // 1,048,576 = 2^20
        let blow = ONLINE_WHIR_STAGES[0].0; // 8
        let n0 = blow * w0; // 8,388,608 = 2^23
        let needed_rows = offset.max(64).div_ceil(c);
        let rd = (needed_rows + 4).max(16).next_power_of_two();
        let mr = rd.trailing_zeros() as usize;
        Self {
            mr,
            mc,
            rd,
            usable_rows: rd - 4,
            c,
            w0,
            blow,
            n0,
            r_total: rd + 30, // `10` GMask + `10` Z_gm + `10` P_prox
            subtables: by_orig,
        }
    }

    pub fn tag_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(12 + self.subtables.len() * 5);
        b.push(self.mr as u8);
        b.push(self.mc as u8);
        b.push(self.blow as u8);
        b.extend_from_slice(&(self.subtables.len() as u16).to_le_bytes());
        for st in &self.subtables {
            b.push(st.m_vars as u8);
            b.extend_from_slice(&(st.base_cell as u32).to_le_bytes());
        }
        b
    }
}

#[derive(Clone, Debug)]
pub enum LinearTermExt10 {
    PointEval {
        subtable: usize,
        point: Vec<Ext10>,
        weight: Ext10,
    },
    SparseGMaskLimbs {
        limb_subtables: [usize; 10],
        cap: usize,
        offset: usize,
        factor: Ext10,
        weights_lsb: Vec<Ext10>,
    },
}

#[derive(Clone, Debug)]
pub struct JointLinearClaimExt10 {
    pub terms: Vec<LinearTermExt10>,
    pub rhs: Ext10,
}

impl JointLinearClaimExt10 {
    pub fn point_eval(subtable: usize, point: Vec<Ext10>, value: Ext10) -> Self {
        Self {
            terms: vec![LinearTermExt10::PointEval {
                subtable,
                point,
                weight: Ext10::ONE,
            }],
            rhs: value,
        }
    }

    pub fn gmask_sum_claim(
        limb_subtables: [usize; 10],
        w_sum: &SparseGMaskSlice,
        g_sum: Ext10,
    ) -> Self {
        Self {
            terms: vec![LinearTermExt10::SparseGMaskLimbs {
                limb_subtables,
                cap: w_sum.cap,
                offset: w_sum.offset,
                factor: Ext10::ONE,
                weights_lsb: w_sum.weights.clone(),
            }],
            rhs: g_sum,
        }
    }

    pub fn hvzk_terminal_weld(
        mut sec_terms: Vec<LinearTermExt10>,
        limb_subtables: [usize; 10],
        w_at: &SparseGMaskSlice,
        rho: Ext10,
        terminal_masked: Ext10,
    ) -> Self {
        sec_terms.push(LinearTermExt10::SparseGMaskLimbs {
            limb_subtables,
            cap: w_at.cap,
            offset: w_at.offset,
            factor: rho,
            weights_lsb: w_at.weights.clone(),
        });
        Self {
            terms: sec_terms,
            rhs: terminal_masked,
        }
    }
}

#[inline]
pub fn hash_joint_online_s0_col50(
    tree_nonce: &[u8; 32],
    col_idx: usize,
    salt: &[u8; 32],
    col_vals: &[u32],
) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 4 + 32 + col_vals.len() * 4);
    buf.extend_from_slice(tree_nonce);
    buf.extend_from_slice(&(col_idx as u32).to_le_bytes());
    buf.extend_from_slice(salt);
    for &v in col_vals {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    cshake256_50(ONLINE_S0_LEAF_DOM_50, &buf)
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirMatrixPartProofExt10 {
    pub gmask_sum: Ext10,
    pub z_gm_masks: [Ext10; 2],
    pub row_sc_rounds: Vec<[Ext10; 3]>,
    pub m_eval: Ext10,
    pub u_eval_at_zeta: Ext10,
    pub p_gm_hat_at_zeta: Ext10,
    pub u_prox_at_zeta: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct WhirBatchOpeningProofExt10 {
    pub matrix_parts: Vec<WhirMatrixPartProofExt10>,
    pub shared_coeff_rounds: Vec<[Ext10; 3]>,
    pub s0_joint_col_vals: Vec<u32>,
    pub s0_salts: Vec<[u8; 32]>,
    pub s0_multiproof: MerkleMultiProof50,
    pub cascade_levels: Vec<WhirCascadeLevelProofExt10>,
    pub final_lockstep_sc: Vec<[Ext10; 3]>,
    pub final_poly: Vec<Ext10>,
}

impl WhirBatchOpeningProofExt10 {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.matrix_parts.len() as u8);
        for mp in &self.matrix_parts {
            out.push(mp.row_sc_rounds.len() as u8);
            let mut hdr = Vec::with_capacity(7 + mp.row_sc_rounds.len() * 3);
            hdr.push(mp.gmask_sum);
            hdr.push(mp.z_gm_masks[0]);
            hdr.push(mp.z_gm_masks[1]);
            hdr.push(mp.p_gm_hat_at_zeta);
            hdr.push(mp.m_eval);
            hdr.push(mp.u_eval_at_zeta);
            hdr.push(mp.u_prox_at_zeta);
            for r in &mp.row_sc_rounds {
                hdr.extend_from_slice(r);
            }
            pack_ext10_slice(&hdr, out);
        }
        out.push(self.shared_coeff_rounds.len() as u8);
        let mut csc = Vec::with_capacity(self.shared_coeff_rounds.len() * 3);
        for r in &self.shared_coeff_rounds {
            csc.extend_from_slice(r);
        }
        pack_ext10_slice(&csc, out);

        pack_bb_31b(&self.s0_joint_col_vals, out);
        out.extend_from_slice(&(self.s0_salts.len() as u32).to_le_bytes());
        for s in &self.s0_salts {
            out.extend_from_slice(s);
        }
        self.s0_multiproof.write_to(out);

        out.push(self.cascade_levels.len() as u8);
        for cl in &self.cascade_levels {
            cl.write_to(out);
        }
        out.push(self.final_lockstep_sc.len() as u8);
        let mut fsc = Vec::with_capacity(self.final_lockstep_sc.len() * 3);
        for r in &self.final_lockstep_sc {
            fsc.extend_from_slice(r);
        }
        pack_ext10_slice(&fsc, out);
        pack_ext10_slice(&self.final_poly, out);
    }

    pub fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_m = cur.read_u8()? as usize;
        if n_m != 4 {
            return Err("invalid WHIR matrix_parts count".into());
        }
        let mut matrix_parts = Vec::with_capacity(n_m);
        for _ in 0..n_m {
            let n_sc = cur.read_u8()? as usize;
            if n_sc == 0 || n_sc > 30 {
                return Err("invalid row_sc_rounds count".into());
            }
            let hdr = unpack_ext10_slice(cur, 7 + n_sc * 3)?;
            if hdr.len() != 7 + n_sc * 3 {
                return Err("matrix_parts header len mismatch".into());
            }
            let row_sc_rounds = (0..n_sc)
                .map(|i| [hdr[7 + 3 * i], hdr[7 + 3 * i + 1], hdr[7 + 3 * i + 2]])
                .collect();
            matrix_parts.push(WhirMatrixPartProofExt10 {
                gmask_sum: hdr[0],
                z_gm_masks: [hdr[1], hdr[2]],
                p_gm_hat_at_zeta: hdr[3],
                m_eval: hdr[4],
                u_eval_at_zeta: hdr[5],
                u_prox_at_zeta: hdr[6],
                row_sc_rounds,
            });
        }
        let n_csc = cur.read_u8()? as usize;
        if n_csc == 0 || n_csc > 24 {
            return Err("invalid shared_coeff_rounds count".into());
        }
        let csc_v = unpack_ext10_slice(cur, n_csc * 3)?;
        if csc_v.len() != n_csc * 3 {
            return Err("shared_coeff_rounds len mismatch".into());
        }
        let shared_coeff_rounds = (0..n_csc)
            .map(|i| [csc_v[3 * i], csc_v[3 * i + 1], csc_v[3 * i + 2]])
            .collect();

        let s0_joint_col_vals = unpack_bb_31b(cur, 1 << 20)?;
        let ns = cur.read_u32()? as usize;
        if ns > 1024 {
            return Err("s0_salts overflow".into());
        }
        let mut s0_salts = Vec::with_capacity(ns);
        for _ in 0..ns {
            s0_salts.push(cur.read_arr32()?);
        }
        let s0_multiproof = MerkleMultiProof50::read_from(cur)?;

        let n_cl = cur.read_u8()? as usize;
        if n_cl == 0 || n_cl > 8 {
            return Err("invalid cascade_levels count".into());
        }
        let mut cascade_levels = Vec::with_capacity(n_cl);
        for _ in 0..n_cl {
            cascade_levels.push(WhirCascadeLevelProofExt10::read_from(cur)?);
        }
        let n_fl = cur.read_u8()? as usize;
        if n_fl == 0 || n_fl > 4 {
            return Err("invalid final_lockstep_sc len".into());
        }
        let fsc_v = unpack_ext10_slice(cur, n_fl * 3)?;
        if fsc_v.len() != n_fl * 3 {
            return Err("final_lockstep_sc len mismatch".into());
        }
        let final_lockstep_sc = (0..n_fl)
            .map(|i| [fsc_v[3 * i], fsc_v[3 * i + 1], fsc_v[3 * i + 2]])
            .collect();
        let final_poly = unpack_ext10_slice(cur, 512)?;

        Ok(Self {
            matrix_parts,
            shared_coeff_rounds,
            s0_joint_col_vals,
            s0_salts,
            s0_multiproof,
            cascade_levels,
            final_lockstep_sc,
            final_poly,
        })
    }
}

/// The weights of the `3 * m_bits` round-mask coefficients, for the mask's sum over the cube and for
/// its value at `r`. Without rounds there is no mask, and both are empty.
fn build_internal_gm_weights_ext10(m_bits: usize, r: &[Ext10]) -> (Vec<Ext10>, Vec<Ext10>) {
    debug_assert_eq!(r.len(), m_bits);
    if m_bits == 0 {
        return (Vec::new(), Vec::new());
    }
    let n_u = 3 * m_bits;
    let sc = bpow(2, (m_bits - 1) as u64);
    let two_sc = bmul(2, sc);
    let mut vg = vec![Ext10::ZERO; n_u];
    let mut vat = vec![Ext10::ZERO; n_u];
    for (j, &rj) in r.iter().enumerate() {
        vg[3 * j] = Ext10::from_bb(two_sc);
        vg[3 * j + 1] = Ext10::from_bb(sc);
        vg[3 * j + 2] = Ext10::from_bb(sc);
        vat[3 * j] = Ext10::ONE;
        vat[3 * j + 1] = rj;
        vat[3 * j + 2] = rj.sq();
    }
    (vg, vat)
}

pub fn verify_online_whir_batch_24l(
    joint_nonce: &[u8; 32],
    joint_root: &Digest400,
    shapes: &[WhirExt10MatrixShape; 4],
    claims: [&[JointLinearClaimExt10]; 4],
    prf: &WhirBatchOpeningProofExt10,
    tr: &mut Ext10Transcript,
) -> Result<usize, String> {
    if prf.matrix_parts.len() != 4 {
        return Err("WHIR batch matrix_parts count mismatch".into());
    }
    let w_max = shapes[0].w0;
    let w_max_bits = w_max.trailing_zeros() as usize;
    if prf.shared_coeff_rounds.len() != w_max_bits {
        return Err("WHIR shared_coeff_rounds length mismatch".into());
    }
    for (mp, sh) in prf.matrix_parts.iter().zip(shapes.iter()) {
        if mp.row_sc_rounds.len() != sh.mc + sh.mr {
            return Err("WHIR matrix part round mismatch".into());
        }
    }

    tr.absorb_nonce32(b"onl_jnonce", joint_nonce);
    tr.absorb_digest50(b"onl_jroot", joint_root);
    for m_idx in 0..4 {
        tr.absorb_u32(b"whir_m_idx", m_idx as u32);
        tr.absorb_bytes(b"whir_m_shape", &shapes[m_idx].tag_bytes());
        tr.absorb_u32(b"whir_m_ncl", claims[m_idx].len() as u32);
        for cl in claims[m_idx] {
            tr.absorb_ext10(b"whir_cl_rhs", cl.rhs);
        }
        tr.absorb_ext10(b"whir_gm_sum", prf.matrix_parts[m_idx].gmask_sum);
    }

    let betas = tr.squeeze_ext10_vec(b"whir_cl_betas", 4, true);
    let rhos = tr.squeeze_ext10_vec(b"whir_gm_rhos", 4, true);

    let mut beta_pows: [Vec<Ext10>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut running = [Ext10::ZERO; 4];
    let mut z_chals: [Vec<Ext10>; 4] = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for m_idx in 0..4 {
        let mut y_batch = Ext10::ZERO;
        let mut b_pw = Ext10::ONE;
        for cl in claims[m_idx] {
            y_batch = y_batch.add(b_pw.mul(cl.rhs));
            beta_pows[m_idx].push(b_pw);
            b_pw = b_pw.mul(betas[m_idx]);
        }
        running[m_idx] = y_batch.add(rhos[m_idx].mul(prf.matrix_parts[m_idx].gmask_sum));
        z_chals[m_idx] = Vec::with_capacity(shapes[m_idx].mc + shapes[m_idx].mr);
    }

    let max_m_bits = shapes.iter().map(|s| s.mc + s.mr).max().unwrap();
    for rd_i in 0..max_m_bits {
        let mut flat = Vec::with_capacity(12);
        let mut active = Vec::with_capacity(4);
        for m_idx in 0..4 {
            let m_bits = shapes[m_idx].mc + shapes[m_idx].mr;
            if rd_i < m_bits {
                let poly = &prf.matrix_parts[m_idx].row_sc_rounds[rd_i];
                let p0 = poly[0];
                let p1 = poly[0].add(poly[1]).add(poly[2]);
                if p0.add(p1) != running[m_idx] {
                    return Err(format!(
                        "WHIR matrix {m_idx} row sumcheck round {rd_i} failed"
                    ));
                }
                flat.extend_from_slice(poly);
                active.push(m_idx);
            }
        }
        tr.absorb_ext10_slice(b"whir_rsc_batch", &flat);
        for (k, &m_idx) in active.iter().enumerate() {
            let lbl = format!("whir_rz_{k}");
            let ri = tr.squeeze_non_binary_ext10(lbl.as_bytes());
            let poly = &prf.matrix_parts[m_idx].row_sc_rounds[rd_i];
            running[m_idx] = eval_poly_ext10(poly, ri);
            z_chals[m_idx].push(ri);
        }
    }

    let ygs_res: Result<Vec<Ext10>, String> = (0..4)
        .into_par_iter()
        .map(|m_idx| {
            let sh = &shapes[m_idx];
            let m_bits = sh.mc + sh.mr;
            let zc = &z_chals[m_idx];
            let has_gmask_terms = claims[m_idx].iter().any(|cl| {
                cl.terms
                    .iter()
                    .any(|t| matches!(t, LinearTermExt10::SparseGMaskLimbs { .. }))
            });
            let cached_eq12 = if has_gmask_terms && m_bits >= 12 {
                Some(build_eq_table_lsb_ext10(&zc[..12]))
            } else {
                None
            };
            let claim_contribs: Result<Vec<Ext10>, String> = claims[m_idx]
                .par_iter()
                .enumerate()
                .map(|(q_idx, cl)| {
                    let mut cl_ev = Ext10::ZERO;
                    for term in &cl.terms {
                        match term {
                            LinearTermExt10::PointEval {
                                subtable,
                                point,
                                weight,
                            } => {
                                if *subtable >= sh.subtables.len() {
                                    return Err("subtable OOB".into());
                                }
                                let st = sh.subtables[*subtable];
                                if point.len() != st.m_vars {
                                    return Err("PointEval dim mismatch".into());
                                }
                                let prefix = st.base_cell >> st.m_vars;
                                let mut p_ev = *weight;
                                for (b, &pt_b) in point.iter().enumerate() {
                                    p_ev = p_ev.mul(eq_lin_ext10(pt_b, zc[b]));
                                }
                                for (b, &zb) in zc.iter().enumerate().take(m_bits).skip(st.m_vars) {
                                    let bit = (prefix >> (b - st.m_vars)) & 1;
                                    p_ev = p_ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                                }
                                cl_ev = cl_ev.add(p_ev);
                            }
                            LinearTermExt10::SparseGMaskLimbs {
                                limb_subtables,
                                cap,
                                offset,
                                factor,
                                weights_lsb,
                            } => {
                                let st0 = *limb_subtables
                                    .first()
                                    .filter(|&&s| s < sh.subtables.len())
                                    .ok_or_else(|| "subtable OOB".to_string())?;
                                let mv = sh.subtables[st0].m_vars;
                                if *cap != (1usize << mv)
                                    || offset.saturating_add(weights_lsb.len()) > *cap
                                {
                                    return Err("SparseGMaskLimbs bounds mismatch".into());
                                }
                                let eq_ref = cached_eq12
                                    .as_deref()
                                    .filter(|e| e.len() == *cap)
                                    .map(alloc::borrow::Cow::Borrowed)
                                    .unwrap_or_else(|| {
                                        alloc::borrow::Cow::Owned(build_eq_table_lsb_ext10(
                                            &zc[..mv],
                                        ))
                                    });
                                let mut lo_dot = Ext10::ZERO;
                                for (w, e) in weights_lsb
                                    .iter()
                                    .zip(eq_ref[*offset..*offset + weights_lsb.len()].iter())
                                {
                                    lo_dot = lo_dot.add(w.mul(*e));
                                }
                                let mut limb_sum = Ext10::ZERO;
                                for (l, &sub_l) in limb_subtables.iter().enumerate() {
                                    if sub_l >= sh.subtables.len()
                                        || sh.subtables[sub_l].m_vars != mv
                                    {
                                        return Err(
                                            "SparseGMaskLimbs limb subtable mismatch".into()
                                        );
                                    }
                                    let pref = sh.subtables[sub_l].base_cell >> mv;
                                    let mut p_ev = Ext10::basis(l);
                                    for (b, &zb) in zc.iter().enumerate().take(m_bits).skip(mv) {
                                        let bit = (pref >> (b - mv)) & 1;
                                        p_ev = p_ev.mul(if bit == 1 {
                                            zb
                                        } else {
                                            Ext10::ONE.sub(zb)
                                        });
                                    }
                                    limb_sum = limb_sum.add(p_ev);
                                }
                                cl_ev = cl_ev.add(factor.mul(limb_sum).mul(lo_dot));
                            }
                        }
                    }
                    Ok(beta_pows[m_idx][q_idx].mul(cl_ev))
                })
                .collect();
            let a_eval = claim_contribs?
                .into_iter()
                .fold(Ext10::ZERO, |acc, v| acc.add(v));
            let mp = &prf.matrix_parts[m_idx];
            let rho_inv = rhos[m_idx].inv().ok_or_else(|| "zero rho".to_string())?;
            Ok(running[m_idx].sub(a_eval.mul(mp.m_eval)).mul(rho_inv))
        })
        .collect();
    let ygs_vec = ygs_res?;
    let mut ygs = [Ext10::ZERO; 4];
    for m_idx in 0..4 {
        ygs[m_idx] = ygs_vec[m_idx];
        let mp = &prf.matrix_parts[m_idx];
        tr.absorb_ext10(b"whir_meval", mp.m_eval);
        tr.absorb_ext10(b"whir_sg", mp.z_gm_masks[0]);
        tr.absorb_ext10(b"whir_sat", mp.z_gm_masks[1]);
    }

    let bgms = tr.squeeze_ext10_vec(b"whir_bgms", 4, true);
    let lam_evs_tail = tr.squeeze_ext10_vec(b"whir_lam_evs", 3, true);
    let lam_gms = tr.squeeze_ext10_vec(b"whir_lam_gms", 8, true);
    let lam_evs = [
        Ext10::ONE,
        lam_evs_tail[0],
        lam_evs_tail[1],
        lam_evs_tail[2],
    ];

    let mut csc_running = Ext10::ZERO;
    for m_idx in 0..4 {
        let mp = &prf.matrix_parts[m_idx];
        let g_hat = mp.gmask_sum.add(bgms[m_idx].mul(mp.z_gm_masks[0]));
        let yg_hat = ygs[m_idx].add(bgms[m_idx].mul(mp.z_gm_masks[1]));
        let (l0, l1) = (lam_gms[2 * m_idx], lam_gms[2 * m_idx + 1]);
        csc_running = csc_running
            .add(lam_evs[m_idx].mul(mp.m_eval))
            .add(l0.mul(g_hat))
            .add(l1.mul(yg_hat));
    }

    let mut zeta = Vec::with_capacity(w_max_bits);
    for (r_idx, poly) in prf.shared_coeff_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != csc_running {
            return Err(format!("WHIR shared coeff sumcheck round {r_idx} failed"));
        }
        tr.absorb_ext10_slice(b"whir_csc", poly);
        let z_i = tr.squeeze_ext10(b"whir_cz", true);
        zeta.push(z_i);
        csc_running = eval_poly_ext10(poly, z_i);
    }

    let mut want_csc = Ext10::ZERO;
    for m_idx in 0..4 {
        let sh = &shapes[m_idx];
        let mp = &prf.matrix_parts[m_idx];
        let mut ve_hi = lam_evs[m_idx];
        for (b, &zc) in z_chals[m_idx][..sh.mc].iter().enumerate() {
            ve_hi = ve_hi.mul(eq_lin_ext10(zc, zeta[b]));
        }
        ve_hi = ve_hi.mul(Ext10::ONE.sub(zeta[sh.mc]));
        want_csc = want_csc.add(ve_hi.mul(mp.u_eval_at_zeta));

        let (l0, l1) = (lam_gms[2 * m_idx], lam_gms[2 * m_idx + 1]);
        let m_bits = sh.mc + sh.mr;
        let (vg, vat) = build_internal_gm_weights_ext10(m_bits, &z_chals[m_idx]);
        let k_gm = (vg.len().saturating_sub(1).max(1) as u64).ilog2() as usize + 1;
        let eq_gm_lo = build_eq_table_lsb_ext10(&zeta[..k_gm]);
        let mut zero_gm_hi = Ext10::ONE;
        for &zt in &zeta[k_gm..] {
            zero_gm_hi = zero_gm_hi.mul(Ext10::ONE.sub(zt));
        }
        let mut vgm_lo = Ext10::ZERO;
        for u in 0..vg.len() {
            vgm_lo = vgm_lo.add(l0.mul(vg[u]).add(l1.mul(vat[u])).mul(eq_gm_lo[u]));
        }
        want_csc = want_csc.add(vgm_lo.mul(zero_gm_hi).mul(mp.p_gm_hat_at_zeta));
    }
    if csc_running != want_csc {
        return Err("WHIR shared coeff sumcheck terminal check failed".into());
    }

    for mp in &prf.matrix_parts {
        tr.absorb_ext10(b"whir_uez", mp.u_eval_at_zeta);
        tr.absorb_ext10(b"whir_pgz", mp.p_gm_hat_at_zeta);
    }

    let mut gammas_per_m = Vec::with_capacity(4);
    for (m_idx, sh) in shapes.iter().enumerate() {
        let non_prox = sh.rd + 20;
        let lbl = format!("whir_gam_{m_idx}");
        gammas_per_m.push(tr.squeeze_ext10_vec(lbl.as_bytes(), non_prox, true));
    }
    for mp in &prf.matrix_parts {
        tr.absorb_ext10(b"whir_uprz", mp.u_prox_at_zeta);
    }

    let mus_tail = tr.squeeze_ext10_vec(b"whir_mus", 3, true);
    let th_evs = tr.squeeze_ext10_vec(b"whir_th_evs", 4, true);
    let th_gms = tr.squeeze_ext10_vec(b"whir_th_gms", 4, true);
    let mus = [Ext10::ONE, mus_tail[0], mus_tail[1], mus_tail[2]];

    let mut f_joint_at_zeta = Ext10::ZERO;
    for m_idx in 0..4 {
        let mp = &prf.matrix_parts[m_idx];
        let fm_z = mp
            .u_prox_at_zeta
            .add(th_evs[m_idx].mul(mp.u_eval_at_zeta))
            .add(th_gms[m_idx].mul(mp.p_gm_hat_at_zeta));
        f_joint_at_zeta = f_joint_at_zeta.add(mus[m_idx].mul(fm_z));
    }

    // Build joint `w_row_all[0..total_rows]` once:
    let total_rows: usize = shapes.iter().map(|s| s.r_total).sum();
    let mut w_row_all = Vec::with_capacity(total_rows);
    for m_idx in 0..4 {
        let sh = &shapes[m_idx];
        let mu = mus[m_idx];
        let eq_row = build_eq_table_lsb_ext10(&z_chals[m_idx][sh.mc..]);
        let mut wr = vec![Ext10::ZERO; sh.r_total];
        for (r, &g_val) in gammas_per_m[m_idx].iter().enumerate() {
            wr[r] = mu.mul(g_val);
        }
        for l in 0..10 {
            wr[sh.rd + 20 + l] = mu.mul(Ext10::basis(l));
        }
        let tev = mu.mul(th_evs[m_idx]);
        for r in 0..sh.rd {
            wr[r] = wr[r].add(tev.mul(eq_row[r]));
        }
        let tgm = mu.mul(th_gms[m_idx]);
        let bgm = bgms[m_idx];
        for l in 0..10 {
            let gl = tgm.mul(Ext10::basis(l));
            wr[sh.rd + l] = wr[sh.rd + l].add(gl);
            wr[sh.rd + 10 + l] = wr[sh.rd + 10 + l].add(gl.mul(bgm));
        }
        w_row_all.extend_from_slice(&wr);
    }
    let n0 = shapes[0].n0;

    verify_progressive_whir_cascade(
        f_joint_at_zeta,
        &zeta,
        &ONLINE_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: ONLINE_FOLD_LEAF_DOM_50,
            node_dom: ONLINE_FOLD_NODE_DOM_50,
        },
        &prf.cascade_levels,
        &prf.final_poly,
        |s0_cols, tr_cb| {
            if prf.s0_salts.len() != s0_cols.len()
                || prf.s0_joint_col_vals.len() != s0_cols.len() * total_rows
            {
                return Err("online Stage-0 column/salt count mismatch".into());
            }
            if prf.s0_joint_col_vals.iter().any(|&v| v >= P_U32) {
                return Err("non-canonical BabyBear felt in s0_joint_col_vals".into());
            }
            let mut raw = Vec::with_capacity(s0_cols.len() * 32);
            for s in &prf.s0_salts {
                raw.extend_from_slice(s);
            }
            tr_cb.absorb_bytes(b"onl_s0_salts", &raw);
            let mut pk = Vec::new();
            pack_bb_31b(&prf.s0_joint_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"onl_s0_cols", &pk);

            let leaf_hashes: Vec<Digest400> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_joint_col_vals[ui * total_rows..(ui + 1) * total_rows];
                    hash_joint_online_s0_col50(joint_nonce, s0_cols[ui], &prf.s0_salts[ui], col)
                })
                .collect();
            let int_h = prf
                .s0_multiproof
                .verify_counted(
                    ONLINE_S0_NODE_DOM_50,
                    joint_nonce,
                    joint_root,
                    n0,
                    s0_cols,
                    &leaf_hashes,
                )
                .ok_or_else(|| "online Stage-0 Merkle multiproof failed".to_string())?;

            let evals: Vec<Ext10> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_joint_col_vals[ui * total_rows..(ui + 1) * total_rows];
                    dot_ext10_bb(&w_row_all, col)
                })
                .collect();
            let map: BTreeMap<usize, Ext10> = s0_cols.iter().copied().zip(evals).collect();
            Ok((map, s0_cols.len() + int_h))
        },
        tr,
    )
}

/// The sparse weights of one mask in the shared coefficient tables: its hypercube sum and its value at the challenges.
pub fn build_spec_weights(
    specs: &[GMaskSpecExt10],
    spec_name: &str,
    r_challenges: &[Ext10],
) -> (SparseGMaskSlice, SparseGMaskSlice) {
    let mut total = 0usize;
    let mut target = None;
    for sp in specs {
        if sp.name == spec_name {
            target = Some((total, sp.num_rounds, sp.deg));
        }
        total += sp.num_rounds * (sp.deg + 1);
    }
    let (off, l, deg) = target.expect("spec_name missing");
    assert_eq!(r_challenges.len(), l);
    let cap = total.max(4).next_power_of_two();
    let scale_g = bpow(2, (l - 1) as u64);
    let two_g = bmul(2, scale_g);
    let slice_len = l * (deg + 1);
    let mut w_sum = Vec::with_capacity(slice_len);
    let mut w_at = Vec::with_capacity(slice_len);
    for &rj in r_challenges {
        w_sum.push(Ext10::from_bb(two_g));
        for _ in 1..=deg {
            w_sum.push(Ext10::from_bb(scale_g));
        }
        let mut r_pw = Ext10::ONE;
        for _ in 0..=deg {
            w_at.push(r_pw);
            r_pw = r_pw.mul(rj);
        }
    }
    (
        SparseGMaskSlice {
            cap,
            offset: off,
            weights: w_sum,
        },
        SparseGMaskSlice {
            cap,
            offset: off,
            weights: w_at,
        },
    )
}
