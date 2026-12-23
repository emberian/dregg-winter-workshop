// SPDX-License-Identifier: AGPL-3.0-or-later
//! `Full24LayerQwen35Receipt` and its verifier: one greedy next token of Qwen3.5-0.8B over sixteen
//! prompt tokens, all 24 layers, the final norm and the 248,320-way argmax.

use crate::ext10::*;
use crate::field::{
    bb_from_i64, pack_bb_31b, unpack_bb_31b, ByteCursor, SubtableMeta, INV2_BB, P_U32,
};
use crate::luts::PublicLuts;
use crate::par::*;
use crate::soundness::{compute_full_24l_composed_soundness, Full24LSoundnessSummary};
use crate::whir::*;
use alloc::{
    collections::BTreeMap,
    format,
    string::{String, ToString},
    vec,
    vec::Vec,
};
use core::ops::{Add, Mul, Neg, Sub};

pub const QWEN_VOCAB_SIZE: usize = 248_320;
pub const QWEN_DEFINED_TOKENS: usize = 248_066;

pub const FULL_24L_MAGIC: &[u8; 8] = b"QW35F24X";

pub const FULL_24L_SEQ_LEN: usize = 16;

pub const LOG_SEQ: usize = 4;

pub const NUM_LAYERS: usize = 24;

pub const NUM_GDN_LAYERS: usize = 18;

pub const NUM_GQA_LAYERS: usize = 6;

pub const D_FF: usize = 3584;

pub const VOCAB_SIZE: usize = QWEN_VOCAB_SIZE; // 248,320

pub const GDN_QKV_DIM: usize = 6144;

pub const GDN_LAYER_INDICES: [usize; NUM_GDN_LAYERS] = [
    0, 1, 2, 4, 5, 6, 8, 9, 10, 12, 13, 14, 16, 17, 18, 20, 21, 22,
];

pub const GQA_LAYER_INDICES: [usize; NUM_GQA_LAYERS] = [3, 7, 11, 15, 19, 23];

pub const S_RES: i64 = 2048;

pub const S_W: i64 = 512;

pub const MAX_ALLOWED_ROW_L1: u32 = 44_000;

pub const MAX_ALLOWED_CONV_L1: u32 = 8_192;

pub const MAX_ALLOWED_GAIN_ABS: u32 = 8_192;

pub const MAX_ALLOWED_GDN_QK_GAIN: u32 = 128;

pub const MAX_ALLOWED_SCALAR_ABS: u32 = 8_192;

const PUB_WEIGHT_TREE_NONCE: [u8; 32] = *b"QW35-24L-PUBWEIGHT-TREE-NONCE-V2";

pub const WST_EMBED: usize = 0; // m = 28: [d: 1024, v: 262144]

pub const WST_GDN_QKV: usize = 1; // m = 28: [d: 1024, c: 8192, g: 32]

pub const WST_MLP_GATE: usize = 2; // m = 27: [d: 1024, j: 4096, l: 32]

pub const WST_MLP_UP: usize = 3; // m = 27: [d: 1024, j: 4096, l: 32]

pub const WST_MLP_DOWN: usize = 4; // m = 27: [j: 4096, d: 1024, l: 32]

pub const WST_GDN_Z: usize = 5; // m = 26: [d: 1024, k: 2048, g: 32]

pub const WST_GDN_OUT: usize = 6; // m = 26: [k: 2048, d: 1024, g: 32]

pub const WST_GQA_Q: usize = 7; // m = 24: [d: 1024, dh: 256, hq: 8, q: 8]

pub const WST_GQA_GATE: usize = 8; // m = 24: [d: 1024, dh: 256, hq: 8, q: 8]

pub const WST_GQA_O: usize = 9; // m = 24: [k: 2048, d: 1024, q: 8]

pub const WST_GQA_K: usize = 10; // m = 22: [d: 1024, dh: 256, hkv: 2, q: 8]

pub const WST_GQA_V: usize = 11; // m = 22: [d: 1024, dh: 256, hkv: 2, q: 8]

pub const WST_GDN_CONV: usize = 12; // m = 20: [kw: 4, c: 8192, g: 32]

pub const WST_GDN_B: usize = 13; // m = 19: [d: 1024, h: 16, g: 32]

pub const WST_GDN_A: usize = 14; // m = 19: [d: 1024, h: 16, g: 32]

pub const WST_NORM1024: usize = 15; // m = 16: [d: 1024, slot: 64]

pub const WST_NORM_GQA256: usize = 16; // m = 15: [d: 256, hslot: 16, q: 8]

pub const WST_NORM_GDN128: usize = 17; // m = 13: [d: 128, gk: 64]

pub const WST_GDN_DT: usize = 18; // m = 9:  [h: 16, g: 32]

pub const WST_GDN_ALOG: usize = 19; // m = 9:  [h: 16, g: 32]

pub const WEIGHT_SUBTABLE_MVARS: [usize; 20] = [
    28, 28, 27, 27, 27, 26, 26, 24, 24, 24, 22, 22, 20, 19, 19, 16, 15, 13, 9, 9,
];

pub fn eval_lt_const_mle(z: &[Ext10], bound: usize) -> Ext10 {
    let m = z.len();
    if bound == 0 {
        return Ext10::ZERO;
    }
    if bound >= (1usize << m) {
        return Ext10::ONE;
    }
    let mut suffix_eq = vec![Ext10::ONE; m + 1];
    for bit in (0..m).rev() {
        let b_val = if ((bound >> bit) & 1) == 1 {
            z[bit]
        } else {
            Ext10::ONE.sub(z[bit])
        };
        suffix_eq[bit] = suffix_eq[bit + 1].mul(b_val);
    }
    let mut acc = Ext10::ZERO;
    for bit in 0..m {
        if ((bound >> bit) & 1) == 1 {
            acc = acc.add(Ext10::ONE.sub(z[bit]).mul(suffix_eq[bit + 1]));
        }
    }
    acc
}

fn eval_cmp_ij_mle(z_i: &[Ext10], z_j: &[Ext10], strict_gt: bool) -> Ext10 {
    let eq_i = build_eq_table_lsb_ext10(z_i);
    let eq_j = build_eq_table_lsb_ext10(z_j);
    let mut acc = Ext10::ZERO;
    for (i, &eq_iv) in eq_i.iter().enumerate() {
        let hi = if strict_gt { i } else { i + 1 };
        let mut s = Ext10::ZERO;
        for &ej in &eq_j[..hi] {
            s = s.add(ej);
        }
        acc = acc.add(eq_iv.mul(s));
    }
    acc
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicWeightWhirShape24L {
    pub mr: usize,
    pub mc: usize,
    pub rd: usize,
    pub usable_rows: usize,
    pub w0: usize,
    pub blow: usize,
    pub n0: usize,
    pub subtables: Vec<SubtableMeta>,
}

impl PublicWeightWhirShape24L {
    pub fn canonical_24l() -> Self {
        let mut offset = 0usize;
        let mut subtables = Vec::with_capacity(WEIGHT_SUBTABLE_MVARS.len());
        for (id, &m_vars) in WEIGHT_SUBTABLE_MVARS.iter().enumerate() {
            assert_eq!(offset & ((1usize << m_vars) - 1), 0);
            subtables.push(SubtableMeta {
                id,
                m_vars,
                base_cell: offset,
            });
            offset += 1usize << m_vars;
        }
        let mc = 22usize;
        let w0 = 1usize << mc; // 4,194,304
        let usable_rows = offset.div_ceil(w0); // 271
        let rd = usable_rows.next_power_of_two(); // 512
        let mr = rd.trailing_zeros() as usize; // 9
        let blow = PUBLIC_WEIGHT_WHIR_STAGES[0].0; // 4
        let n0 = blow * w0; // 16,777,216 = 2^24
        Self {
            mr,
            mc,
            rd,
            usable_rows,
            w0,
            blow,
            n0,
            subtables,
        }
    }

    fn tag_bytes(&self) -> Vec<u8> {
        let mut b = Vec::with_capacity(12 + self.subtables.len() * 5);
        b.push(self.mr as u8);
        b.push(self.mc as u8);
        b.push(self.blow as u8);
        b.extend_from_slice(&(self.usable_rows as u16).to_le_bytes());
        b.extend_from_slice(&(self.subtables.len() as u16).to_le_bytes());
        for st in &self.subtables {
            b.push(st.m_vars as u8);
            b.extend_from_slice(&(st.base_cell as u32).to_le_bytes());
        }
        b
    }
}

/// Public 24-layer checkpoint commitment (`WeightModelRoot24L`) with 50-byte (`400`-bit) `cSHAKE256`
/// roots binding all `320` `model.language_model.*` tensors + `QwenBpeRom` + `< P/2` wrap-freedom guards.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightModelRoot24L {
    pub weight_whir_root: Digest400,
    pub safetensors_param_root: Digest400,
    pub bpe_rom_root: Digest400,
    pub max_row_l1: u32,
    pub max_conv_l1: u32,
    pub max_gain_abs: u32,
    pub max_gdn_qk_gain: u32,
    pub max_scalar_abs: u32,
}

impl WeightModelRoot24L {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.weight_whir_root);
        out.extend_from_slice(&self.safetensors_param_root);
        out.extend_from_slice(&self.bpe_rom_root);
        out.extend_from_slice(&self.max_row_l1.to_le_bytes());
        out.extend_from_slice(&self.max_conv_l1.to_le_bytes());
        out.extend_from_slice(&self.max_gain_abs.to_le_bytes());
        out.extend_from_slice(&self.max_gdn_qk_gain.to_le_bytes());
        out.extend_from_slice(&self.max_scalar_abs.to_le_bytes());
    }

    pub(crate) fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        Ok(Self {
            weight_whir_root: read_digest50(cur)?,
            safetensors_param_root: read_digest50(cur)?,
            bpe_rom_root: read_digest50(cur)?,
            max_row_l1: cur.read_u32()?,
            max_conv_l1: cur.read_u32()?,
            max_gain_abs: cur.read_u32()?,
            max_gdn_qk_gain: cur.read_u32()?,
            max_scalar_abs: cur.read_u32()?,
        })
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut cur = ByteCursor::new(bytes);
        let root = Self::read_from(&mut cur)?;
        if cur.remaining() != 0 {
            return Err("trailing bytes in WeightModelRoot24L".into());
        }
        Ok(root)
    }

    pub(crate) fn absorb_into(&self, tr: &mut Ext10Transcript) {
        tr.absorb_digest50(b"w24l_whir_root", &self.weight_whir_root);
        tr.absorb_digest50(b"w24l_param_root", &self.safetensors_param_root);
        tr.absorb_digest50(b"w24l_bpe_root", &self.bpe_rom_root);
        tr.absorb_u32(b"w24l_max_l1", self.max_row_l1);
        tr.absorb_u32(b"w24l_conv_l1", self.max_conv_l1);
        tr.absorb_u32(b"w24l_gain_abs", self.max_gain_abs);
        tr.absorb_u32(b"w24l_qk_gain", self.max_gdn_qk_gain);
        tr.absorb_u32(b"w24l_scalar_abs", self.max_scalar_abs);
    }
}

#[inline]
fn hash_pub_w_col_cshake50(col_idx: usize, col: &[u32]) -> Digest400 {
    let mut buf = Vec::with_capacity(32 + 4 + col.len() * 4);
    buf.extend_from_slice(&PUB_WEIGHT_TREE_NONCE);
    buf.extend_from_slice(&(col_idx as u32).to_le_bytes());
    for &v in col {
        buf.extend_from_slice(&v.to_le_bytes());
    }
    cshake256_50(PUB_W_S0_LEAF_DOM_50, &buf)
}

#[derive(Clone, Debug)]
pub struct PublicWeightClaim24L {
    pub terms: Vec<(usize, Vec<Ext10>, Ext10)>,
    pub rhs: Ext10,
}

impl PublicWeightClaim24L {
    pub fn point_eval(subtable: usize, point: Vec<Ext10>, rhs: Ext10) -> Self {
        Self {
            terms: vec![(subtable, point, Ext10::ONE)],
            rhs,
        }
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PublicWeightOpeningProof24L {
    pub row_sc_rounds: Vec<[Ext10; 3]>,
    pub col_sc_rounds: Vec<[Ext10; 3]>,
    pub u_eval_at_zeta: Ext10,
    pub u_prox_at_zeta: Ext10,
    pub s0_col_vals: Vec<u32>,
    pub s0_multiproof: MerkleMultiProof50,
    pub cascade_levels: Vec<WhirCascadeLevelProofExt10>,
    pub final_poly: Vec<Ext10>,
}

impl PublicWeightOpeningProof24L {
    pub fn write_to(&self, out: &mut Vec<u8>) {
        out.push(self.row_sc_rounds.len() as u8);
        out.push(self.col_sc_rounds.len() as u8);
        let mut hdr =
            Vec::with_capacity(2 + (self.row_sc_rounds.len() + self.col_sc_rounds.len()) * 3);
        hdr.push(self.u_eval_at_zeta);
        hdr.push(self.u_prox_at_zeta);
        for r in &self.row_sc_rounds {
            hdr.extend_from_slice(r);
        }
        for r in &self.col_sc_rounds {
            hdr.extend_from_slice(r);
        }
        pack_ext10_slice(&hdr, out);
        pack_bb_31b(&self.s0_col_vals, out);
        self.s0_multiproof.write_to(out);
        out.push(self.cascade_levels.len() as u8);
        for cl in &self.cascade_levels {
            cl.write_to(out);
        }
        pack_ext10_slice(&self.final_poly, out);
    }

    pub(crate) fn read_from(cur: &mut ByteCursor<'_>) -> Result<Self, String> {
        let n_rsc = cur.read_u8()? as usize;
        let n_csc = cur.read_u8()? as usize;
        if n_rsc != 9 || n_csc != 22 {
            return Err("invalid PublicWeightOpeningProof24L round counts".into());
        }
        let need = 2 + (n_rsc + n_csc) * 3;
        let hdr = unpack_ext10_slice(cur, need)?;
        if hdr.len() != need {
            return Err("PublicWeightOpeningProof24L header mismatch".into());
        }
        let u_eval_at_zeta = hdr[0];
        let u_prox_at_zeta = hdr[1];
        let row_sc_rounds = (0..n_rsc)
            .map(|i| [hdr[2 + 3 * i], hdr[2 + 3 * i + 1], hdr[2 + 3 * i + 2]])
            .collect();
        let col_sc_rounds = (0..n_csc)
            .map(|i| {
                let st = 2 + 3 * (n_rsc + i);
                [hdr[st], hdr[st + 1], hdr[st + 2]]
            })
            .collect();
        let s0_col_vals = unpack_bb_31b(cur, 1 << 20)?;
        let s0_multiproof = MerkleMultiProof50::read_from(cur)?;
        let n_cl = cur.read_u8()? as usize;
        if n_cl == 0 || n_cl > 8 {
            return Err("invalid PublicWeightOpeningProof24L cascade count".into());
        }
        let mut cascade_levels = Vec::with_capacity(n_cl);
        for _ in 0..n_cl {
            cascade_levels.push(WhirCascadeLevelProofExt10::read_from(cur)?);
        }
        let final_poly = unpack_ext10_slice(cur, 256)?;
        Ok(Self {
            row_sc_rounds,
            col_sc_rounds,
            u_eval_at_zeta,
            u_prox_at_zeta,
            s0_col_vals,
            s0_multiproof,
            cascade_levels,
            final_poly,
        })
    }
}

pub fn verify_public_weight_whir_24l(
    root: &Digest400,
    sh: &PublicWeightWhirShape24L,
    claims: &[PublicWeightClaim24L],
    prf: &PublicWeightOpeningProof24L,
    tr: &mut Ext10Transcript,
) -> Result<usize, String> {
    if prf.row_sc_rounds.len() != sh.mr || prf.col_sc_rounds.len() != sh.mc {
        return Err("PublicWeightOpeningProof24L round count mismatch".into());
    }
    tr.absorb_digest50(b"pubw_root", root);
    tr.absorb_bytes(b"pubw_shape", &sh.tag_bytes());
    tr.absorb_u32(b"pubw_ncl", claims.len() as u32);
    for cl in claims {
        tr.absorb_u32(b"pubw_nterms", cl.terms.len() as u32);
        for (st_id, pt, w) in &cl.terms {
            tr.absorb_u32(b"pubw_stid", *st_id as u32);
            tr.absorb_ext10_slice(b"pubw_pt", pt);
            tr.absorb_ext10(b"pubw_wt", *w);
        }
        tr.absorb_ext10(b"pubw_rhs", cl.rhs);
    }
    let beta = tr.squeeze_ext10(b"pubw_beta", true);
    let mut running = Ext10::ZERO;
    let mut beta_pows = Vec::with_capacity(claims.len());
    let mut b_pw = Ext10::ONE;
    for cl in claims {
        running = running.add(b_pw.mul(cl.rhs));
        beta_pows.push(b_pw);
        b_pw = b_pw.mul(beta);
    }

    let mut r_row = Vec::with_capacity(sh.mr);
    for (i, poly) in prf.row_sc_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != running {
            return Err(format!("PublicWeight row sumcheck round {i} failed"));
        }
        tr.absorb_ext10_slice(b"pubw_rsc", poly);
        let ch = tr.squeeze_ext10(b"pubw_rz", true);
        r_row.push(ch);
        running = eval_poly_ext10(poly, ch);
    }

    let mut zeta = Vec::with_capacity(sh.mc);
    for (i, poly) in prf.col_sc_rounds.iter().enumerate() {
        let p0 = poly[0];
        let p1 = poly[0].add(poly[1]).add(poly[2]);
        if p0.add(p1) != running {
            return Err(format!("PublicWeight col sumcheck round {i} failed"));
        }
        tr.absorb_ext10_slice(b"pubw_csc", poly);
        let ch = tr.squeeze_ext10(b"pubw_cz", true);
        zeta.push(ch);
        running = eval_poly_ext10(poly, ch);
    }

    let mut z_full = Vec::with_capacity(sh.mc + sh.mr);
    z_full.extend_from_slice(&zeta);
    z_full.extend_from_slice(&r_row);
    let m_bits = sh.mc + sh.mr;
    let claim_evs: Result<Vec<Ext10>, String> = claims
        .par_iter()
        .enumerate()
        .map(|(q_idx, cl)| {
            let bp = beta_pows[q_idx];
            let mut acc = Ext10::ZERO;
            for (st_id, pt, w) in &cl.terms {
                if *st_id >= sh.subtables.len() {
                    return Err("PublicWeight subtable OOB".into());
                }
                let st = sh.subtables[*st_id];
                if pt.len() != st.m_vars {
                    return Err("PublicWeight point len mismatch".into());
                }
                let prefix = st.base_cell >> st.m_vars;
                let mut ev = bp.mul(*w);
                for (b, &pb) in pt.iter().enumerate() {
                    ev = ev.mul(eq_lin_ext10(pb, z_full[b]));
                }
                for (b, &zb) in z_full.iter().enumerate().take(m_bits).skip(st.m_vars) {
                    let bit = (prefix >> (b - st.m_vars)) & 1;
                    ev = ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                }
                acc = acc.add(ev);
            }
            Ok(acc)
        })
        .collect();
    let v_at_zeta = claim_evs?
        .into_iter()
        .fold(Ext10::ZERO, |acc, v| acc.add(v));
    if running != v_at_zeta.mul(prf.u_eval_at_zeta) {
        return Err("PublicWeight col sumcheck terminal check failed".into());
    }

    tr.absorb_ext10(b"pubw_uez", prf.u_eval_at_zeta);
    let gammas = tr.squeeze_ext10_vec(b"pubw_gammas", sh.usable_rows, true);
    tr.absorb_ext10(b"pubw_uprz", prf.u_prox_at_zeta);
    let th_ev = tr.squeeze_ext10(b"pubw_thev", true);

    let eq_row = build_eq_table_lsb_ext10(&r_row);
    let mut w_row = Vec::with_capacity(sh.usable_rows);
    for (r, &eq_rv) in eq_row.iter().enumerate().take(sh.usable_rows) {
        w_row.push(gammas[r].add(th_ev.mul(eq_rv)));
    }
    let f0_at_zeta = prf.u_prox_at_zeta.add(th_ev.mul(prf.u_eval_at_zeta));

    verify_progressive_whir_cascade(
        f0_at_zeta,
        &zeta,
        &PUBLIC_WEIGHT_WHIR_STAGES,
        ProgressiveCascadeDomains {
            leaf_dom: PUB_W_FOLD_LEAF_DOM_50,
            node_dom: PUB_W_FOLD_NODE_DOM_50,
        },
        &prf.cascade_levels,
        &prf.final_poly,
        |s0_cols, tr_cb| {
            if prf.s0_col_vals.len() != s0_cols.len() * sh.usable_rows {
                return Err("PublicWeight s0_col_vals count mismatch".into());
            }
            if prf.s0_col_vals.iter().any(|&v| v >= P_U32) {
                return Err("non-canonical BabyBear element in PublicWeight s0_col_vals".into());
            }
            let mut pk = Vec::new();
            pack_bb_31b(&prf.s0_col_vals, &mut pk);
            tr_cb.absorb_bytes(b"pubw_s0_cols", &pk);

            let leaf_hashes: Vec<Digest400> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_col_vals[ui * sh.usable_rows..(ui + 1) * sh.usable_rows];
                    hash_pub_w_col_cshake50(s0_cols[ui], col)
                })
                .collect();
            let int_h = prf
                .s0_multiproof
                .verify_counted(
                    PUB_W_S0_NODE_DOM_50,
                    &PUB_WEIGHT_TREE_NONCE,
                    root,
                    sh.n0,
                    s0_cols,
                    &leaf_hashes,
                )
                .ok_or_else(|| "PublicWeight Stage-0 Merkle multiproof failed".to_string())?;

            let evals: Vec<Ext10> = (0..s0_cols.len())
                .into_par_iter()
                .map(|ui| {
                    let col = &prf.s0_col_vals[ui * sh.usable_rows..(ui + 1) * sh.usable_rows];
                    dot_ext10_bb(&w_row, col)
                })
                .collect();
            let map: BTreeMap<usize, Ext10> = s0_cols.iter().copied().zip(evals).collect();
            Ok((map, s0_cols.len() + int_h))
        },
        tr,
    )
}

const M0_QKV: usize = 0; // 22: [c: 8192, t: 16, g: 32]

const M0_REM_QKV: usize = 1; // 22

const M0_CONV_PRE: usize = 2; // 22: [c: 8192, t: 16, g: 32]

const M0_REM_CONV: usize = 3; // 22

const M0_CONV_SILU: usize = 4; // 22: [d: 128, h: 16, sec: 4, t: 16, g: 32]

const M0_Z_PROJ: usize = 5; // 20: [k: 2048, t: 16, g: 32]

const M0_REM_Z: usize = 6; // 20

const M0_Z_SILU: usize = 7; // 20

const M0_GATED: usize = 8; // 20

const M0_REM_GATED: usize = 9; // 20

const M0_V_BETA: usize = 10; // 20: [d: 128, h: 16, t: 16, g: 32]

const M0_REM_VBETA: usize = 11; // 20

const M0_U_WY: usize = 12; // 20: [d: 128, h: 16, t: 16, g: 32]

const M0_REM_UWY: usize = 13; // 20

const M0_Y_WY: usize = 14; // 20: [d: 128, h: 16, t: 16, g: 32]

const M0_REM_YWY: usize = 15; // 20

const M0_ATTN_OUT: usize = 16; // 19: [d: 1024, t: 16, g: 32]

const M0_REM_OUT: usize = 17; // 19

const M0_GAMMA: usize = 18; // 17: [h: 16, i: 16, j: 16, g: 32]

const M0_REM_GAMMA: usize = 19; // 17

const M0_DKK: usize = 20; // 17: [h: 16, i: 16, j: 16, g: 32]

const M0_REM_DKK: usize = 21; // 17

const M0_BG: usize = 22; // 17

const M0_REM_BG: usize = 23; // 17

const M0_L_WY: usize = 24; // 17

const M0_REM_LWY: usize = 25; // 17

const M0_DQK: usize = 26; // 17

const M0_REM_DQK: usize = 27; // 17

const M0_A_WY: usize = 28; // 17

const M0_REM_AWY: usize = 29; // 17

const M0_B_PROJ: usize = 30; // 13: [h: 16, t: 16, g: 32]

const M0_REM_B: usize = 31; // 13

const M0_A_PROJ: usize = 32; // 13

const M0_REM_A: usize = 33; // 13

const M0_BETA_Q10: usize = 34; // 13

const M0_SP_IN: usize = 35; // 13

const M0_SP_Q8: usize = 36; // 13

const M0_G_EXP: usize = 37; // 13

const M0_REM_GEXP: usize = 38; // 13

const M0_ALPHA_Q12: usize = 39; // 13

const M1_Q_RAW: usize = 0; // 18: [dh: 256, hq: 8, t: 16, q: 8]

const M1_REM_Q: usize = 1; // 18

const M1_GATE: usize = 2; // 18

const M1_REM_GATE: usize = 3; // 18

const M1_QH_R: usize = 4; // 18

const M1_REM_ROPE_Q: usize = 5; // 18

const M1_AO_H: usize = 6; // 18

const M1_REM_AOH: usize = 7; // 18

const M1_SIG_GATE: usize = 8; // 18

const M1_AO_G: usize = 9; // 18

const M1_REM_AOG: usize = 10; // 18

const M1_ATTN_OUT: usize = 11; // 17: [d: 1024, t: 16, q: 8]

const M1_REM_OUT: usize = 12; // 17

const M1_K_RAW: usize = 13; // 16: [dh: 256, hkv: 2, t: 16, q: 8]

const M1_REM_K: usize = 14; // 16

const M1_V_PROJ: usize = 15; // 16

const M1_REM_V: usize = 16; // 16

const M1_KH_R: usize = 17; // 16

const M1_REM_ROPE_K: usize = 18; // 16

const M1_SC_Q8: usize = 19; // 14: [tj: 16, ti: 16, hq: 8, q: 8]

const M1_REM_SC: usize = 20; // 14

const M1_SEL_MAX: usize = 21; // 14

const M1_U_SM: usize = 22; // 14

const M1_E_SM_RAW: usize = 23; // 14

const M1_E_SM: usize = 24; // 14

const M1_P_SM: usize = 25; // 14

const M1_REM_PSM: usize = 26; // 14

const M1_DIFF_PSM: usize = 27; // 14

const M1_M_MAX: usize = 28; // 10: [ti: 16, hq: 8, q: 8]

const M1_Z_SM: usize = 29; // 10: [1..=65536] on active rows

const M1_Z_SM_M1: usize = 30; // 10: `Z_SM - 1` in `[0, 65536)` on active rows (`q < 6`), `0` on `q >= 6`

const M2_MLP_GATE: usize = 0; // 21: [j: 4096, t: 16, l: 32]

const M2_REM_GATE: usize = 1; // 21

const M2_MLP_UP: usize = 2; // 21

const M2_REM_UP: usize = 3; // 21

const M2_GATE_SILU: usize = 4; // 21

const M2_SWIGLU: usize = 5; // 21

const M2_REM_SWIGLU: usize = 6; // 21

const M2_H_CARRY: usize = 7; // 19: [d: 1024, t: 16, b: 32] (`b=0`: embed, `b=l+1`: `h_out[l]`)

const M2_H_IN: usize = 8; // 19: [d: 1024, t: 16, b: 32] (`b=l`: `h_in[l]`, `b=24`: `final_in`)

const M2_H_MID: usize = 9; // 19: [d: 1024, t: 16, l: 32]

const M2_MLP_OUT: usize = 10; // 19: [d: 1024, t: 16, l: 32]

const M2_REM_MLPOUT: usize = 11; // 19

const M2_LOGITS: usize = 12; // 18: [v: 262144]

const M2_REM_LOGITS: usize = 13; // 18

const M2_DIFF_ARGMAX: usize = 14; // 18

const RGRP_SQLO: usize = 0; // m_full

const RGRP_SQHI: usize = 1; // m_full

const RGRP_RSQ: usize = 2; // m_full

const RGRP_UQ9: usize = 3; // m_full

const RGRP_RU: usize = 4; // m_full

const RGRP_YOUT: usize = 5; // m_full

const RGRP_RY: usize = 6; // m_full

const RGRP_B128_LO: usize = 7; // m_full - 4

const RGRP_B128_HI: usize = 8; // m_full - 4

const RGRP_RB128: usize = 9; // m_full - 4

const RGRP_MS_LO: usize = 10; // m_row

const RGRP_MS_HI: usize = 11; // m_row

const RGRP_RMS: usize = 12; // m_row

const RGRP_POW4: usize = 13; // m_row

const RGRP_POW2: usize = 14; // m_row

const RGRP_HPOW2: usize = 15; // m_row

const RGRP_UMS: usize = 16; // m_row

const RGRP_RMLUT: usize = 17; // m_row

const RGRP_RNORM: usize = 18; // m_row

const RGRP_DIFF_NORM: usize = 19; // m_row

const RGRP_RHO_LO: usize = 20; // m_row

const RGRP_RHO_HI: usize = 21; // m_row

const RGRP_RRHO: usize = 22; // m_row

const RGRP_DIFF_RHO: usize = 23; // m_row

const RGRP_STRIDE: usize = 24;

const M3_COUNT: usize = 3 * RGRP_STRIDE; // 72

#[derive(Clone, Copy, Debug)]
struct RmsGroupCfg {
    grp: usize,
    log_d: usize,
    m_row: usize,
    gain_div: i64,
    wst_gain: usize,
}

const RMS_CFGS: [RmsGroupCfg; 3] = [
    // Group 0: `Norm1024`: `[d: 1024, t: 16, slot: 64]` (`m_row = 10`, `m_full = 20`)
    RmsGroupCfg {
        grp: 0,
        log_d: 10,
        m_row: 10,
        gain_div: 1024,
        wst_gain: WST_NORM1024,
    },
    // Group 1: `NormGdn128`: `[d: 128, h: 16, t: 16, gk: 64]` (`m_row = 14`, `m_full = 21`)
    RmsGroupCfg {
        grp: 1,
        log_d: 7,
        m_row: 14,
        gain_div: 1024,
        wst_gain: WST_NORM_GDN128,
    },
    // Group 2: `NormGqa256`: `[d: 256, hslot: 16, t: 16, q: 8]` (`m_row = 11`, `m_full = 19`)
    RmsGroupCfg {
        grp: 2,
        log_d: 8,
        m_row: 11,
        gain_div: 2048,
        wst_gain: WST_NORM_GQA256,
    },
];

#[derive(Clone, Copy, Debug)]
struct VirtualRangeSlice {
    mat_id: usize,
    subtable: usize,
    m_vars: usize,
    base_cell: usize,
    add_const_bb: u32,
}

#[derive(Clone, Debug)]
struct RangeBucketPlan {
    m_tab: usize,
    m_wit: usize,
    slices: Vec<VirtualRangeSlice>,
}

fn canonical_range_bucket_plans() -> Vec<RangeBucketPlan> {
    // Group every range check `(mat_id, st, mv, lo, hi)` into power-of-two `m_tab` ceiling:
    // If `hi - lo == 1 << m_tab`, one slice is needed (`0` upper-shift slice).
    // If `hi - lo < 1 << m_tab`, emit two slices (`-lo` and `-lo + (1<<m_tab) - (hi - lo)`) in that `m_tab`.
    let mut raw_specs: Vec<(usize, usize, usize, i64, i64)> = Vec::with_capacity(180);
    raw_specs.extend_from_slice(&[
        (0, M0_QKV, 22, -30_000, 30_000),
        (0, M0_REM_QKV, 22, 0, 512),
        (0, M0_REM_CONV, 22, 0, 512),
        (0, M0_CONV_SILU, 22, -15_800, 15_800),
        (0, M0_REM_Z, 20, 0, 512),
        (0, M0_GATED, 20, -22_000, 22_000),
        (0, M0_REM_GATED, 20, 0, 256),
        (0, M0_V_BETA, 20, -30_000, 30_000),
        (0, M0_REM_VBETA, 20, 0, 256),
        (0, M0_U_WY, 20, -28_500, 28_500),
        (0, M0_REM_UWY, 20, 0, 512),
        (0, M0_Y_WY, 20, -30_000, 30_000),
        (0, M0_REM_YWY, 20, 0, 1024),
        (0, M0_ATTN_OUT, 19, -30_000, 30_000),
        (0, M0_REM_OUT, 19, 0, 64),
        (0, M0_GAMMA, 17, 0, 1024),
        (0, M0_REM_GAMMA, 17, 0, 4096),
        (0, M0_DKK, 17, -4096, 4096),
        (0, M0_REM_DKK, 17, 0, 512),
        (0, M0_BG, 17, 0, 2048),
        (0, M0_REM_BG, 17, 0, 1024),
        (0, M0_L_WY, 17, -2048, 2048),
        (0, M0_REM_LWY, 17, 0, 512),
        (0, M0_DQK, 17, -4096, 4096),
        (0, M0_REM_DQK, 17, 0, 724),
        (0, M0_A_WY, 17, -2048, 2048),
        (0, M0_REM_AWY, 17, 0, 512),
        (0, M0_REM_B, 13, 0, 512),
        (0, M0_A_PROJ, 13, -30_000, 30_000),
        (0, M0_REM_A, 13, 0, 512),
        (0, M0_REM_GEXP, 13, 0, 512),
        (1, M1_Q_RAW, 18, -15_800, 15_800),
        (1, M1_REM_Q, 18, 0, 512),
        (1, M1_REM_GATE, 18, 0, 512),
        (1, M1_QH_R, 18, -1920, 1920),
        (1, M1_REM_ROPE_Q, 18, 0, 4096),
        (1, M1_AO_H, 18, -30_000, 30_000),
        (1, M1_REM_AOH, 18, 0, 2048),
        (1, M1_AO_G, 18, -22_000, 22_000),
        (1, M1_REM_AOG, 18, 0, 1024),
        (1, M1_ATTN_OUT, 17, -30_000, 30_000),
        (1, M1_REM_OUT, 17, 0, 64),
        (1, M1_K_RAW, 16, -15_800, 15_800),
        (1, M1_REM_K, 16, 0, 512),
        (1, M1_V_PROJ, 16, -28_000, 28_000),
        (1, M1_REM_V, 16, 0, 512),
        (1, M1_KH_R, 16, -1920, 1920),
        (1, M1_REM_ROPE_K, 16, 0, 4096),
        (1, M1_SC_Q8, 14, -16_384, 16_384),
        (1, M1_REM_SC, 14, 0, 64),
        (1, M1_P_SM, 14, 0, 2049),
        (1, M1_REM_PSM, 14, 0, 65_536),
        (1, M1_DIFF_PSM, 14, 0, 65_536),
        (1, M1_M_MAX, 10, -16_384, 16_384),
        (1, M1_Z_SM_M1, 10, 0, 65_536),
        (2, M2_REM_GATE, 21, 0, 512),
        (2, M2_MLP_UP, 21, -30_000, 30_000),
        (2, M2_REM_UP, 21, 0, 512),
        (2, M2_SWIGLU, 21, -22_000, 22_000),
        (2, M2_REM_SWIGLU, 21, 0, 512),
        (2, M2_H_CARRY, 19, -30_000, 30_000),
        (2, M2_H_IN, 19, -30_000, 30_000),
        (2, M2_H_MID, 19, -30_000, 30_000),
        (2, M2_MLP_OUT, 19, -30_000, 30_000),
        (2, M2_REM_MLPOUT, 19, 0, 32),
        (2, M2_LOGITS, 18, -30_000, 30_000),
        (2, M2_REM_LOGITS, 18, 0, 512),
        (2, M2_DIFF_ARGMAX, 18, 0, 65_536),
    ]);

    for cfg in RMS_CFGS {
        let b = cfg.grp * RGRP_STRIDE;
        let mf = cfg.log_d + cfg.m_row;
        let mb = mf - 4;
        let mr = cfg.m_row;
        let div_ms = (1usize << cfg.log_d) / 32;
        let y_bound = if cfg.grp == 0 { 22_000 } else { 30_000 };
        let ms_hi_bound = if cfg.grp == 0 { 3_800 } else { 7_650 };
        raw_specs.extend_from_slice(&[
            (3, b + RGRP_SQLO, mf, 0, 8192),
            (3, b + RGRP_SQHI, mf, 0, 7650),
            (3, b + RGRP_RSQ, mf, 0, 16),
            (3, b + RGRP_UQ9, mf, -16_384, 16_384),
            (3, b + RGRP_RU, mf, 0, 2048),
            (3, b + RGRP_YOUT, mf, -y_bound, y_bound),
            (3, b + RGRP_RY, mf, 0, cfg.gain_div),
            (3, b + RGRP_B128_LO, mb, 0, 8192),
            (3, b + RGRP_B128_HI, mb, 0, 1910),
            (3, b + RGRP_RB128, mb, 0, 32),
            (3, b + RGRP_MS_LO, mr, 0, 8192),
            (3, b + RGRP_MS_HI, mr, 0, ms_hi_bound),
            (3, b + RGRP_RMS, mr, 0, div_ms as i64),
            (3, b + RGRP_RNORM, mr, 0, 16_384),
            (3, b + RGRP_DIFF_NORM, mr, 0, 16_384),
            (3, b + RGRP_RHO_LO, mr, 0, 4096),
            (3, b + RGRP_RHO_HI, mr, 0, 64),
            (3, b + RGRP_RRHO, mr, 0, 128),
            (3, b + RGRP_DIFF_RHO, mr, 0, 128),
        ]);
    }

    // Group into 3 clean `m_tab` tiers: `9` (`512`), `13` (`8192`), `16` (`65536`), splitting any bucket `> 2^{24}`.
    let mut by_tab: BTreeMap<usize, Vec<(usize, usize, usize, u32)>> = BTreeMap::new();
    for (mat_id, st, mv, lo, hi) in raw_specs {
        let width = hi - lo;
        let m_tab = if width <= 512 {
            9usize
        } else if width <= 8192 {
            13usize
        } else {
            16usize
        };
        let tab_cap = 1i64 << m_tab;
        let entry = by_tab.entry(m_tab).or_default();
        entry.push((mat_id, st, mv, bb_from_i64(-lo)));
        if width < tab_cap {
            entry.push((mat_id, st, mv, bb_from_i64(-lo + (tab_cap - width))));
        }
    }

    let max_bucket_cells = 1usize << 24; // Every bucket has `m_wit <= 24`.
    let mut plans = Vec::new();
    for (m_tab, mut items) in by_tab {
        items.sort_by_key(|item| core::cmp::Reverse(item.2));
        let mut cur_slices = Vec::new();
        let mut cur_off = 0usize;
        for (mat_id, st, mv, add_c) in items {
            let sz = 1usize << mv;
            if cur_off + sz > max_bucket_cells && !cur_slices.is_empty() {
                let m_wit = cur_off
                    .max(1usize << m_tab)
                    .next_power_of_two()
                    .trailing_zeros() as usize;
                plans.push(RangeBucketPlan {
                    m_tab,
                    m_wit,
                    slices: cur_slices,
                });
                cur_slices = Vec::new();
                cur_off = 0;
            }
            debug_assert_eq!(cur_off & (sz - 1), 0);
            cur_slices.push(VirtualRangeSlice {
                mat_id,
                subtable: st,
                m_vars: mv,
                base_cell: cur_off,
                add_const_bb: add_c,
            });
            cur_off += sz;
        }
        if !cur_slices.is_empty() {
            let m_wit = cur_off
                .max(1usize << m_tab)
                .next_power_of_two()
                .trailing_zeros() as usize;
            plans.push(RangeBucketPlan {
                m_tab,
                m_wit,
                slices: cur_slices,
            });
        }
    }
    plans
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecSecEinSumOpening {
    pub prf: BlindedEinSumExt10Proof,
    pub left_at_r: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecPubWeightEinSumOpening {
    pub prf: BlindedEinSumExt10Proof,
    pub weight_at_r: Ext10,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Full24LayerQwen35Receipt {
    pub model_root: WeightModelRoot24L,
    pub prompt_tokens: [u32; FULL_24L_SEQ_LEN],
    pub emitted_next_token_id: u32,
    pub claimed_max_logit: i32,
    pub online_tree_nonce: [u8; 32],
    pub online_joint_root: Digest400,
    pub range_d1b_proofs: Vec<D1bRangeExt10Proof>,
    pub lut_d1b_proofs: [D1bRangeExt10Proof; 5],
    pub weight_matmul_proofs: Vec<SecPubWeightEinSumOpening>,
    pub pub_ind_proofs: Vec<BlindedEinSumExt10Proof>,
    pub sec_sec_proofs: Vec<SecSecEinSumOpening>,
    pub d1b_eval_count: u16,
    pub init_eval_count: u16,
    pub linear_point_evals: Vec<Ext10>,
    pub weight_whir_proof: PublicWeightOpeningProof24L,
    pub online_whir_proof: WhirBatchOpeningProofExt10,
}

impl Full24LayerQwen35Receipt {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(2_200_000);
        out.extend_from_slice(FULL_24L_MAGIC);
        self.model_root.write_to(&mut out);
        for &t in &self.prompt_tokens {
            out.extend_from_slice(&t.to_le_bytes());
        }
        out.extend_from_slice(&self.emitted_next_token_id.to_le_bytes());
        out.extend_from_slice(&self.claimed_max_logit.to_le_bytes());
        out.extend_from_slice(&self.online_tree_nonce);
        out.extend_from_slice(&self.online_joint_root);
        out.push(self.range_d1b_proofs.len() as u8);
        for p in &self.range_d1b_proofs {
            p.write_to(&mut out);
        }
        for p in &self.lut_d1b_proofs {
            p.write_to(&mut out);
        }
        out.push(self.weight_matmul_proofs.len() as u8);
        for wp in &self.weight_matmul_proofs {
            wp.prf.write_to(&mut out);
            out.extend_from_slice(&wp.weight_at_r.to_bytes());
        }
        out.push(self.pub_ind_proofs.len() as u8);
        for ip in &self.pub_ind_proofs {
            ip.write_to(&mut out);
        }
        out.push(self.sec_sec_proofs.len() as u8);
        for sp in &self.sec_sec_proofs {
            sp.prf.write_to(&mut out);
            out.extend_from_slice(&sp.left_at_r.to_bytes());
        }
        out.extend_from_slice(&self.d1b_eval_count.to_le_bytes());
        out.extend_from_slice(&self.init_eval_count.to_le_bytes());
        pack_ext10_slice(&self.linear_point_evals, &mut out);
        self.weight_whir_proof.write_to(&mut out);
        self.online_whir_proof.write_to(&mut out);
        out
    }

    /// Where the receipt's bytes go.
    pub fn sizes(&self) -> Vec<(&'static str, usize)> {
        let len = |f: &dyn Fn(&mut Vec<u8>)| {
            let mut b = Vec::new();
            f(&mut b);
            b.len()
        };
        let felts = |v: &[u32]| len(&|b| pack_bb_31b(v, b));
        let exts = |v: &[Ext10]| len(&|b| pack_ext10_slice(v, b));
        let (w, o) = (&self.weight_whir_proof, &self.online_whir_proof);
        let levels = || w.cascade_levels.iter().chain(&o.cascade_levels);
        let d1b = self.range_d1b_proofs.iter().chain(&self.lut_d1b_proofs);
        let mut out = vec![
            ("lookup trees", d1b.map(|p| len(&|b| p.write_to(b))).sum()),
            (
                "blinded sumchecks",
                self.weight_matmul_proofs
                    .iter()
                    .map(|p| &p.prf)
                    .chain(&self.pub_ind_proofs)
                    .chain(self.sec_sec_proofs.iter().map(|p| &p.prf))
                    .map(|p| len(&|b| p.write_to(b)))
                    .sum(),
            ),
            ("weight columns", felts(&w.s0_col_vals)),
            ("weight column paths", len(&|b| w.s0_multiproof.write_to(b))),
            ("online columns", felts(&o.s0_joint_col_vals)),
            (
                "online column paths and salts",
                len(&|b| o.s0_multiproof.write_to(b)) + 32 * o.s0_salts.len(),
            ),
            (
                "folded fibers",
                levels().map(|c| exts(&c.opened_fibers)).sum(),
            ),
            (
                "folded fiber paths",
                levels().map(|c| len(&|b| c.multiproof.write_to(b))).sum(),
            ),
        ];
        let known: usize = out.iter().map(|x| x.1).sum();
        out.push((
            "evaluations, roots and the rest",
            self.to_bytes().len() - known,
        ));
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, String> {
        let mut cur = ByteCursor::new(bytes);
        let magic = cur.read_exact(8)?;
        if magic != FULL_24L_MAGIC {
            return Err("invalid Full24LayerQwen35Receipt magic".into());
        }
        let model_root = WeightModelRoot24L::read_from(&mut cur)?;
        let mut prompt_tokens = [0u32; FULL_24L_SEQ_LEN];
        for slot in &mut prompt_tokens {
            *slot = cur.read_u32()?;
        }
        let emitted_next_token_id = cur.read_u32()?;
        let claimed_max_logit = i32::from_le_bytes(cur.read_exact(4)?.try_into().unwrap());
        let online_tree_nonce = cur.read_arr32()?;
        let online_joint_root = read_digest50(&mut cur)?;
        let n_rng = cur.read_u8()? as usize;
        if n_rng == 0 || n_rng > 16 {
            return Err("invalid range_d1b_proofs count".into());
        }
        let mut range_d1b_proofs = Vec::with_capacity(n_rng);
        for _ in 0..n_rng {
            range_d1b_proofs.push(D1bRangeExt10Proof::read_from(&mut cur)?);
        }
        let lut_d1b_proofs = [
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
            D1bRangeExt10Proof::read_from(&mut cur)?,
        ];
        let n_wm = cur.read_u8()? as usize;
        if n_wm > 32 {
            return Err("invalid weight_matmul_proofs count".into());
        }
        let mut weight_matmul_proofs = Vec::with_capacity(n_wm);
        for _ in 0..n_wm {
            let prf = BlindedEinSumExt10Proof::read_from(&mut cur)?;
            let weight_at_r = read_ext10_raw(&mut cur)?;
            weight_matmul_proofs.push(SecPubWeightEinSumOpening { prf, weight_at_r });
        }
        let n_pi = cur.read_u8()? as usize;
        if n_pi > 32 {
            return Err("invalid pub_ind_proofs count".into());
        }
        let mut pub_ind_proofs = Vec::with_capacity(n_pi);
        for _ in 0..n_pi {
            pub_ind_proofs.push(BlindedEinSumExt10Proof::read_from(&mut cur)?);
        }
        let n_ss = cur.read_u8()? as usize;
        if n_ss > 64 {
            return Err("invalid sec_sec_proofs count".into());
        }
        let mut sec_sec_proofs = Vec::with_capacity(n_ss);
        for _ in 0..n_ss {
            let prf = BlindedEinSumExt10Proof::read_from(&mut cur)?;
            let left_at_r = read_ext10_raw(&mut cur)?;
            sec_sec_proofs.push(SecSecEinSumOpening { prf, left_at_r });
        }
        let d1b_eval_count = u16::from_le_bytes(cur.read_exact(2)?.try_into().unwrap());
        let init_eval_count = u16::from_le_bytes(cur.read_exact(2)?.try_into().unwrap());
        let linear_point_evals = unpack_ext10_slice(&mut cur, 512)?;
        if (d1b_eval_count as usize) + (init_eval_count as usize) > linear_point_evals.len() {
            return Err("linear_point_evals segment counts exceed slice len".into());
        }
        let weight_whir_proof = PublicWeightOpeningProof24L::read_from(&mut cur)?;
        let online_whir_proof = WhirBatchOpeningProofExt10::read_from(&mut cur)?;
        if cur.remaining() != 0 {
            return Err(format!(
                "trailing {} bytes in Full24LayerQwen35Receipt",
                cur.remaining()
            ));
        }
        let parsed = Self {
            model_root,
            prompt_tokens,
            emitted_next_token_id,
            claimed_max_logit,
            online_tree_nonce,
            online_joint_root,
            range_d1b_proofs,
            lut_d1b_proofs,
            weight_matmul_proofs,
            pub_ind_proofs,
            sec_sec_proofs,
            d1b_eval_count,
            init_eval_count,
            linear_point_evals,
            weight_whir_proof,
            online_whir_proof,
        };
        if parsed.to_bytes().as_slice() != bytes {
            return Err("non-canonical Full24LayerQwen35Receipt byte representation".into());
        }
        Ok(parsed)
    }
}

fn all_gmask_specs_24l() -> Vec<GMaskSpecExt10> {
    vec![
        GMaskSpecExt10::new("wm_gdn_qkv", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_z", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_b", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_a", 5 + 10, 3),
        GMaskSpecExt10::new("wm_gdn_out", 5 + 11, 3),
        GMaskSpecExt10::new("wm_gdn_conv", 18 + 2, 3),
        GMaskSpecExt10::new("wm_gdn_sp_alog", 9, 3),
        GMaskSpecExt10::new("wm_gqa_q", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_gate", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_k", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_v", 3 + 10, 3),
        GMaskSpecExt10::new("wm_gqa_o", 3 + 11, 3),
        GMaskSpecExt10::new("wm_mlp_gate", 5 + 10, 3),
        GMaskSpecExt10::new("wm_mlp_up", 5 + 10, 3),
        GMaskSpecExt10::new("wm_mlp_down", 5 + 12, 3),
        GMaskSpecExt10::new("wm_lm_head", 1 + 9, 3),
        GMaskSpecExt10::new("wm_rms0_gain", 20, 3),
        GMaskSpecExt10::new("wm_rms1_gain", 21, 3),
        GMaskSpecExt10::new("wm_rms2_gain", 19, 3),
        GMaskSpecExt10::new("pi_gdn_gamma_zc", 17, 3),
        GMaskSpecExt10::new("pi_gdn_lwy_slt", 17, 3),
        GMaskSpecExt10::new("pi_gdn_awy_ut", 17, 3),
        GMaskSpecExt10::new("pi_gqa_rope_q_diag", 18, 3),
        GMaskSpecExt10::new("pi_gqa_rope_q_cross", 18, 3),
        GMaskSpecExt10::new("pi_gqa_rope_k_diag", 16, 3),
        GMaskSpecExt10::new("pi_gqa_rope_k_cross", 16, 3),
        GMaskSpecExt10::new("pi_gqa_sc_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_sel_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_usm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_esm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_psm_caus", 14, 3),
        GMaskSpecExt10::new("pi_gqa_dpsm_caus", 14, 3),
        GMaskSpecExt10::new("pi_rms0_dnorm", 10, 3),
        GMaskSpecExt10::new("pi_rms1_dnorm", 14, 3),
        GMaskSpecExt10::new("pi_rms2_dnorm", 11, 3),
        GMaskSpecExt10::new("ss_gdn_gamma_rec", 17, 3),
        GMaskSpecExt10::new("ss_gdn_dkk", 9 + 7, 3),
        GMaskSpecExt10::new("ss_gdn_bg", 17, 3),
        GMaskSpecExt10::new("ss_gdn_lwy", 17, 3),
        GMaskSpecExt10::new("ss_gdn_dqk", 9 + 7, 3),
        GMaskSpecExt10::new("ss_gdn_awy", 17, 3),
        GMaskSpecExt10::new("ss_gdn_vbeta", 20, 3),
        GMaskSpecExt10::new("ss_gdn_uwy_solve", 9 + 4, 3),
        GMaskSpecExt10::new("ss_gdn_ywy_read", 9 + 4, 3),
        GMaskSpecExt10::new("ss_gdn_gated", 20, 3),
        GMaskSpecExt10::new("ss_gqa_qk", 10 + 8, 3),
        GMaskSpecExt10::new("ss_gqa_sel_bool", 14, 3),
        GMaskSpecExt10::new("ss_gqa_sel_max", 14, 3),
        GMaskSpecExt10::new("ss_gqa_psm_div", 14, 3),
        GMaskSpecExt10::new("ss_gqa_pv", 6 + 4, 3),
        GMaskSpecExt10::new("ss_gqa_aog", 18, 3),
        GMaskSpecExt10::new("ss_mlp_swiglu", 21, 3),
        GMaskSpecExt10::new("ss_rms0_sq", 20, 3),
        GMaskSpecExt10::new("ss_rms0_p4u", 10, 3),
        GMaskSpecExt10::new("ss_rms0_p2r", 10, 3),
        GMaskSpecExt10::new("ss_rms0_xrho", 20, 3),
        GMaskSpecExt10::new("ss_rms1_sq", 21, 3),
        GMaskSpecExt10::new("ss_rms1_p4u", 14, 3),
        GMaskSpecExt10::new("ss_rms1_p2r", 14, 3),
        GMaskSpecExt10::new("ss_rms1_xrho", 21, 3),
        GMaskSpecExt10::new("ss_rms2_sq", 19, 3),
        GMaskSpecExt10::new("ss_rms2_p4u", 11, 3),
        GMaskSpecExt10::new("ss_rms2_p2r", 11, 3),
        GMaskSpecExt10::new("ss_rms2_xrho", 19, 3),
    ]
}

fn concat_pts(parts: &[&[Ext10]]) -> Vec<Ext10> {
    let len: usize = parts.iter().map(|p| p.len()).sum();
    let mut out = Vec::with_capacity(len);
    for p in parts {
        out.extend_from_slice(p);
    }
    out
}

fn bits_to_ext10(val: usize, num_bits: usize) -> Vec<Ext10> {
    (0..num_bits)
        .map(|b| {
            if ((val >> b) & 1) == 1 {
                Ext10::ONE
            } else {
                Ext10::ZERO
            }
        })
        .collect()
}

fn online_shapes_24l(num_range_buckets: usize) -> [WhirExt10MatrixShape; 4] {
    let m0_vars = [
        22, 22, 22, 22, 22, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20, 19, 19, 17, 17, 17, 17, 17,
        17, 17, 17, 17, 17, 17, 17, 13, 13, 13, 13, 13, 13, 13, 13, 13, 13,
    ];
    let m1_vars = [
        18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18, 17, 17, 16, 16, 16, 16, 16, 16, 14, 14, 14, 14,
        14, 14, 14, 14, 14, 10, 10, 10,
    ];
    let plans = canonical_range_bucket_plans();
    assert_eq!(plans.len(), num_range_buckets);
    let mut m2_vars = vec![
        21, 21, 21, 21, 21, 21, 21, 19, 19, 19, 19, 19, 18, 18, 18, 17, 15, 15, 15, 15, 12, 12, 12,
        12, 12, 12, 12, 12, 12, 12,
    ];
    for pl in &plans {
        m2_vars.push(pl.m_tab);
    }
    let mut m3_vars = Vec::with_capacity(M3_COUNT);
    for cfg in RMS_CFGS {
        let mf = cfg.log_d + cfg.m_row;
        let mb = mf - 4;
        let mr = cfg.m_row;
        m3_vars.extend_from_slice(&[
            mf, mf, mf, mf, mf, mf, mf, mb, mb, mb, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr, mr,
            mr, mr,
        ]);
    }
    [
        WhirExt10MatrixShape::new_zk_mc19(&m0_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m1_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m2_vars),
        WhirExt10MatrixShape::new_zk_mc19(&m3_vars),
    ]
}

const M2D_MULT_RSQRT: usize = 15; // 17

const M2D_MULT_SILU: usize = 16; // 15

const M2D_MULT_SIG: usize = 17; // 15

const M2D_MULT_SP: usize = 18; // 15

const M2D_MULT_EXPNEG: usize = 19; // 15

const M2D_GM_LIMBS: [usize; 10] = [20, 21, 22, 23, 24, 25, 26, 27, 28, 29];

const M2D_RANGE_MULT_BASE: usize = 30;

/// Canonical interactive Fiat-Shamir round count of `Full24LayerQwen35Receipt` (`480 < 512`):
/// - `1` (`tup_beta`s + `alpha`s) + `1` (`etas_s0`) + `325` (`step = 0..=24` lockstep `D1b` GKR) = `327`,
/// - `1` (`z_*` parallel squeeze) + `22` (`rho`s + `21` lockstep `BlindedEinSum` rounds) = `23`,
/// - `58` (`PublicWeight` WHIR: `1` `beta` + `9` `row_sc` + `22` `col_sc` + `1` `gammas` + `1` `th_ev`
///   + `[5 + 6 + 6 + 6]` 4-stage progressive cascade + `1` final shift queries),
/// - `72` (`Online` WHIR: `1` `betas + rhos` + `26` `mc=19, mr_max=7` lockstep `row_sc`
///   + `1` `bgms + lams` + `20` `shared_csc` + `1` `gammas` + `1` `mus + ths`
///   + `[6 + 5 + 5 + 5]` 4-stage progressive cascade + `1` final shift queries).
///
/// Total = `327 + 23 + 58 + 72` = `480 < 512`.
pub const FULL_24L_EXPECTED_INTERACTIVE_ROUNDS: usize = 480;

/// Linear claims the opening of the public weights, and of the four online matrices, reduces.
const WEIGHT_CLAIMS: usize = 21;
const ONLINE_CLAIMS: usize = 411;

type WitPtMapFn = fn(&[Ext10]) -> Vec<Ext10>;

fn absorb_terminal_einsum_batch(
    tr: &mut Ext10Transcript,
    term_evs: &[Ext10],
    wm_proofs: &[SecPubWeightEinSumOpening],
    ss_proofs: &[SecSecEinSumOpening],
) {
    let mut buf = Vec::with_capacity(term_evs.len() + wm_proofs.len() + ss_proofs.len());
    buf.extend_from_slice(term_evs);
    for wp in wm_proofs {
        buf.push(wp.weight_at_r);
    }
    for sp in ss_proofs {
        buf.push(sp.left_at_r);
    }
    tr.absorb_ext10_slice(b"term_es_batch", &buf);
}

fn eval_rms_group_act_mle(g_idx: usize, z_row: &[Ext10]) -> Ext10 {
    match g_idx {
        0 => {
            let s5 = z_row[9];
            let s_lo = &z_row[4..9];
            Ext10::ONE
                .sub(s5)
                .mul(eval_lt_const_mle(s_lo, 25))
                .add(s5.mul(eval_lt_const_mle(s_lo, 24)))
        }
        1 => eval_lt_const_mle(&z_row[8..14], 54),
        _ => eval_lt_const_mle(&z_row[..4], 10).mul(eval_lt_const_mle(&z_row[8..11], 6)),
    }
}

#[inline]
fn ext10_is_canonical(x: Ext10) -> bool {
    x.is_canonical()
}

fn d1b_proof_is_canonical(p: &D1bRangeExt10Proof) -> bool {
    ext10_is_canonical(p.root_q)
        && ext10_is_canonical(p.rem_leaf_eval)
        && ext10_is_canonical(p.mult_leaf_eval)
        && p.layers.iter().all(|l| {
            ext10_is_canonical(l.p_lo)
                && ext10_is_canonical(l.p_hi)
                && ext10_is_canonical(l.q_lo)
                && ext10_is_canonical(l.q_hi)
                && l.rounds
                    .iter()
                    .all(|m| m.iter().copied().all(ext10_is_canonical))
        })
}

fn blinded_einsum_is_canonical(p: &BlindedEinSumExt10Proof) -> bool {
    ext10_is_canonical(p.gmask_sum)
        && p.rounds
            .iter()
            .all(|r| r.iter().copied().all(ext10_is_canonical))
}

fn cascade_levels_canonical(levels: &[WhirCascadeLevelProofExt10]) -> bool {
    levels.iter().all(|cl| {
        cl.ood_evals.iter().copied().all(ext10_is_canonical)
            && cl
                .lockstep_sc
                .iter()
                .all(|r| r.iter().copied().all(ext10_is_canonical))
            && cl.opened_fibers.iter().copied().all(ext10_is_canonical)
    })
}

fn validate_receipt_canonical_invariants(receipt: &Full24LayerQwen35Receipt) -> Result<(), String> {
    if !receipt.range_d1b_proofs.iter().all(d1b_proof_is_canonical)
        || !receipt.lut_d1b_proofs.iter().all(d1b_proof_is_canonical)
    {
        return Err("non-canonical Ext10 limb in D1b proof".into());
    }
    if !receipt
        .weight_matmul_proofs
        .iter()
        .all(|w| blinded_einsum_is_canonical(&w.prf) && ext10_is_canonical(w.weight_at_r))
        || !receipt
            .pub_ind_proofs
            .iter()
            .all(blinded_einsum_is_canonical)
        || !receipt
            .sec_sec_proofs
            .iter()
            .all(|s| blinded_einsum_is_canonical(&s.prf) && ext10_is_canonical(s.left_at_r))
        || !receipt
            .linear_point_evals
            .iter()
            .copied()
            .all(ext10_is_canonical)
    {
        return Err("non-canonical Ext10 limb in sumcheck / linear evals".into());
    }
    let wp = &receipt.weight_whir_proof;
    if !ext10_is_canonical(wp.u_eval_at_zeta)
        || !ext10_is_canonical(wp.u_prox_at_zeta)
        || !wp
            .row_sc_rounds
            .iter()
            .chain(wp.col_sc_rounds.iter())
            .all(|r| r.iter().copied().all(ext10_is_canonical))
        || !cascade_levels_canonical(&wp.cascade_levels)
        || !wp.final_poly.iter().copied().all(ext10_is_canonical)
    {
        return Err("non-canonical Ext10 limb in PublicWeightOpeningProof24L".into());
    }
    let op = &receipt.online_whir_proof;
    if op.final_lockstep_sc != vec![[Ext10::ZERO; 3]] {
        return Err(
            "non-zero reserved final_lockstep_sc in online WhirBatchOpeningProofExt10".into(),
        );
    }
    if !op.matrix_parts.iter().all(|mp| {
        ext10_is_canonical(mp.gmask_sum)
            && mp.z_gm_masks.iter().copied().all(ext10_is_canonical)
            && mp
                .row_sc_rounds
                .iter()
                .all(|r| r.iter().copied().all(ext10_is_canonical))
            && ext10_is_canonical(mp.m_eval)
            && ext10_is_canonical(mp.u_eval_at_zeta)
            && ext10_is_canonical(mp.p_gm_hat_at_zeta)
            && ext10_is_canonical(mp.u_prox_at_zeta)
    }) || op.s0_joint_col_vals.iter().any(|&x| x >= P_U32)
        || !op
            .shared_coeff_rounds
            .iter()
            .all(|r| r.iter().copied().all(ext10_is_canonical))
        || !cascade_levels_canonical(&op.cascade_levels)
        || !op.final_poly.iter().copied().all(ext10_is_canonical)
    {
        return Err("non-canonical limb in online WhirBatchOpeningProofExt10".into());
    }
    Ok(())
}

/// Compute the deterministic integer-millibit Composed Soundness Summary (`[CDHZ25]` / `[DKT26]`)
/// for the canonical 24-layer Qwen3.5 receipt parameters.
pub fn canonical_full_24l_soundness_summary() -> Full24LSoundnessSummary {
    let range_plans = canonical_range_bucket_plans();
    let range_dims: Vec<(usize, usize)> = range_plans.iter().map(|p| (p.m_wit, p.m_tab)).collect();
    let lut_dims_and_cols = [
        (23usize, 15usize, 2usize),
        (19, 15, 2),
        (15, 15, 2),
        (15, 15, 2),
        (17, 17, 5),
    ];
    let gm_specs = all_gmask_specs_24l();
    let es_rounds: Vec<usize> = gm_specs.iter().map(|s| s.num_rounds).collect();
    compute_full_24l_composed_soundness(
        &range_dims,
        &lut_dims_and_cols,
        &es_rounds,
        WEIGHT_CLAIMS,
        ONLINE_CLAIMS,
        FULL_24L_EXPECTED_INTERACTIVE_ROUNDS,
    )
}

/// Verifies a receipt against the pinned weights and the caller's prompt. It must have exactly the
/// dimensions of the soundness ledger: 480 rounds, 21 weight claims and 411 online claims, within
/// 32,768 hash queries.
pub fn verify_full_24l_qwen35_receipt(
    luts: &PublicLuts,
    expected_model_root: &WeightModelRoot24L,
    expected_prompt_tokens: &[u32; FULL_24L_SEQ_LEN],
    receipt: &Full24LayerQwen35Receipt,
) -> Result<(), String> {
    if &receipt.model_root != expected_model_root {
        return Err("WeightModelRoot24L mismatch".into());
    }
    if &receipt.prompt_tokens != expected_prompt_tokens {
        return Err("prompt_tokens mismatch".into());
    }
    if receipt.model_root.max_row_l1 > MAX_ALLOWED_ROW_L1
        || receipt.model_root.max_conv_l1 > MAX_ALLOWED_CONV_L1
        || receipt.model_root.max_gain_abs > MAX_ALLOWED_GAIN_ABS
        || receipt.model_root.max_gdn_qk_gain > MAX_ALLOWED_GDN_QK_GAIN
        || receipt.model_root.max_scalar_abs > MAX_ALLOWED_SCALAR_ABS
    {
        return Err("WeightModelRoot24L L1 wrap-freedom bounds exceeded".into());
    }
    validate_receipt_canonical_invariants(receipt)?;
    for &tid in expected_prompt_tokens {
        if (tid as usize) >= QWEN_DEFINED_TOKENS {
            return Err("prompt token ID out of QwenBpeRom defined range".into());
        }
    }
    if (receipt.emitted_next_token_id as usize) >= VOCAB_SIZE {
        return Err("emitted_next_token_id out of vocab_size".into());
    }
    if !(-30_000..30_000).contains(&receipt.claimed_max_logit) {
        return Err("claimed_max_logit out of [-30000, 30000)".into());
    }

    let range_plans = canonical_range_bucket_plans();
    if receipt.range_d1b_proofs.len() != range_plans.len() {
        return Err("range_d1b_proofs count mismatch".into());
    }
    if receipt.weight_matmul_proofs.len() != 19
        || receipt.pub_ind_proofs.len() != 16
        || receipt.sec_sec_proofs.len() != 29
    {
        return Err("subproof vector count mismatch".into());
    }

    let d1b_cnt = receipt.d1b_eval_count as usize;
    let init_cnt = receipt.init_eval_count as usize;
    if d1b_cnt + init_cnt > receipt.linear_point_evals.len() {
        return Err("linear_point_evals segment overflow".into());
    }
    let d1b_slice = &receipt.linear_point_evals[..d1b_cnt];
    let init_slice = &receipt.linear_point_evals[d1b_cnt..d1b_cnt + init_cnt];
    let term_slice = &receipt.linear_point_evals[d1b_cnt + init_cnt..];

    let shapes = online_shapes_24l(range_plans.len());
    let pub_w_shape = PublicWeightWhirShape24L::canonical_24l();
    let gm_specs = all_gmask_specs_24l();
    let gm_limb_ids = M2D_GM_LIMBS;

    let mut tr = Ext10Transcript::new(b"QW35-FULL24L-AUDIT-EXT10-V2");
    receipt.model_root.absorb_into(&mut tr);
    for (i, &t) in receipt.prompt_tokens.iter().enumerate() {
        tr.absorb_u32(b"tok_in", (i as u32) ^ (t << 5));
        tr.absorb_u32(b"tok_id", t);
    }
    tr.absorb_u32(b"tok_out", receipt.emitted_next_token_id);
    tr.absorb_u32(b"max_logit", receipt.claimed_max_logit as u32);
    tr.absorb_nonce32(b"onl_nonce", &receipt.online_tree_nonce);
    tr.absorb_digest50(b"onl_root", &receipt.online_joint_root);

    // Step A & B: Verify lockstep 13-Tree `D1b` LogUp-GKR:
    let mut d1b_specs: Vec<D1bVerifierSpec<'_>> = Vec::with_capacity(range_plans.len() + 5);
    let mut d1b_prf_refs: Vec<&D1bRangeExt10Proof> = Vec::with_capacity(range_plans.len() + 5);
    for (pl, prf) in range_plans.iter().zip(receipt.range_d1b_proofs.iter()) {
        d1b_specs.push(D1bVerifierSpec::Range {
            m_wit: pl.m_wit,
            m_tab: pl.m_tab,
        });
        d1b_prf_refs.push(prf);
    }
    let lut_specs = [
        D1bVerifierSpec::TuplePublic {
            m_wit: 23,
            m_tab: 15,
            pub_cols: vec![&luts.silu_x_bb, &luts.silu_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 19,
            m_tab: 15,
            pub_cols: vec![&luts.sig_x_bb, &luts.sig_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 15,
            m_tab: 15,
            pub_cols: vec![&luts.sp_x_bb, &luts.sp_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 15,
            m_tab: 15,
            pub_cols: vec![&luts.expneg_u_bb, &luts.expneg_y_bb],
        },
        D1bVerifierSpec::TuplePublic {
            m_wit: 17,
            m_tab: 17,
            pub_cols: vec![
                &luts.rsqrt_norm_cols[0],
                &luts.rsqrt_norm_cols[1],
                &luts.rsqrt_norm_cols[2],
                &luts.rsqrt_norm_cols[3],
                &luts.rsqrt_norm_cols[4],
            ],
        },
    ];
    d1b_specs.extend(lut_specs);
    for prf in &receipt.lut_d1b_proofs {
        d1b_prf_refs.push(prf);
    }
    let (tup_betas, mut all_z_leaves) =
        verify_d1b_lockstep_batch_ext10(&d1b_specs, &d1b_prf_refs, &mut tr)?;
    let lut_z_vec = all_z_leaves.split_off(range_plans.len());
    let range_z_leaves = all_z_leaves;
    let [z_silu, z_sig, z_sp, z_en, z_rsq]: [Vec<Ext10>; 5] = lut_z_vec.try_into().ok().unwrap();
    let [beta_silu, beta_sig, beta_sp, beta_en, beta_rsq]: [Ext10; 5] =
        tup_betas.try_into().ok().unwrap();

    let mut online_claims: [Vec<JointLinearClaimExt10>; 4] =
        [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    let mut weight_claims: Vec<PublicWeightClaim24L> = Vec::with_capacity(32);

    let mut d1b_cur = 0usize;
    let next_d1b_ev = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= d1b_slice.len() {
            return Err("d1b_slice underflow".into());
        }
        let v = d1b_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let pull_d1b_eval = |mat_id: usize,
                         st: usize,
                         pt: Vec<Ext10>,
                         cur: &mut usize,
                         onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_d1b_ev(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };

    for (b_idx, ((pl, prf), z_leaf)) in range_plans
        .iter()
        .zip(receipt.range_d1b_proofs.iter())
        .zip(range_z_leaves.iter())
        .enumerate()
    {
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2D_RANGE_MULT_BASE + b_idx,
            z_leaf[..pl.m_tab].to_vec(),
            prf.mult_leaf_eval,
        ));
        let mut by_mat: [Vec<LinearTermExt10>; 4] =
            [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
        let mut const_sum = Ext10::ZERO;
        for sl in &pl.slices {
            let prefix = sl.base_cell >> sl.m_vars;
            let mut pref_ev = Ext10::ONE;
            for (b, &zb) in z_leaf[sl.m_vars..pl.m_wit].iter().enumerate() {
                let bit = (prefix >> b) & 1;
                pref_ev = pref_ev.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
            }
            const_sum = const_sum.add(pref_ev.scale_bb(sl.add_const_bb));
            by_mat[sl.mat_id].push(LinearTermExt10::PointEval {
                subtable: sl.subtable,
                point: z_leaf[..sl.m_vars].to_vec(),
                weight: pref_ev,
            });
        }
        let mut total_ev = const_sum;
        for m_id in 0..4 {
            if !by_mat[m_id].is_empty() {
                let mv = next_d1b_ev(&mut d1b_cur)?;
                total_ev = total_ev.add(mv);
                online_claims[m_id].push(JointLinearClaimExt10 {
                    terms: core::mem::take(&mut by_mat[m_id]),
                    rhs: mv,
                });
            }
        }
        if total_ev != prf.rem_leaf_eval {
            return Err("virtual range D1b rem_leaf_eval sum mismatch".into());
        }
    }

    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SILU,
        z_silu[..15].to_vec(),
        receipt.lut_d1b_proofs[0].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SIG,
        z_sig[..15].to_vec(),
        receipt.lut_d1b_proofs[1].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_SP,
        z_sp[..15].to_vec(),
        receipt.lut_d1b_proofs[2].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_EXPNEG,
        z_en[..15].to_vec(),
        receipt.lut_d1b_proofs[3].mult_leaf_eval,
    ));
    online_claims[2].push(JointLinearClaimExt10::point_eval(
        M2D_MULT_RSQRT,
        z_rsq[..17].to_vec(),
        receipt.lut_d1b_proofs[4].mult_leaf_eval,
    ));

    {
        let c_x = pull_d1b_eval(
            0,
            M0_CONV_PRE,
            z_silu[..22].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let c_y = pull_d1b_eval(
            0,
            M0_CONV_SILU,
            z_silu[..22].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let m_x = pull_d1b_eval(
            2,
            M2_MLP_GATE,
            z_silu[..21].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let m_y = pull_d1b_eval(
            2,
            M2_GATE_SILU,
            z_silu[..21].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let z_x = pull_d1b_eval(
            0,
            M0_Z_PROJ,
            z_silu[..20].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let z_y = pull_d1b_eval(
            0,
            M0_Z_SILU,
            z_silu[..20].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_silu[22]);
        let p1 = z_silu[22].mul(Ext10::ONE.sub(z_silu[21]));
        let p2 = z_silu[22].mul(z_silu[21]).mul(Ext10::ONE.sub(z_silu[20]));
        let wx = p0.mul(c_x).add(p1.mul(m_x)).add(p2.mul(z_x));
        let wy = p0.mul(c_y).add(p1.mul(m_y)).add(p2.mul(z_y));
        if wx.add(beta_silu.mul(wy)) != receipt.lut_d1b_proofs[0].rem_leaf_eval {
            return Err("SiLU virtual LUT leaf weld failed".into());
        }
    }
    {
        let g_x = pull_d1b_eval(
            1,
            M1_GATE,
            z_sig[..18].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_y = pull_d1b_eval(
            1,
            M1_SIG_GATE,
            z_sig[..18].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let b_x = pull_d1b_eval(
            0,
            M0_B_PROJ,
            z_sig[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let b_y = pull_d1b_eval(
            0,
            M0_BETA_Q10,
            z_sig[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_sig[18]);
        let mut p1 = z_sig[18];
        for &zb in &z_sig[13..18] {
            p1 = p1.mul(Ext10::ONE.sub(zb));
        }
        let pad_ind = Ext10::ONE.sub(eval_lt_const_mle(&z_sig, (1 << 18) + (1 << 13)));
        let wx = p0.mul(g_x).add(p1.mul(b_x));
        let wy = p0.mul(g_y).add(p1.mul(b_y)).add(pad_ind.scale_bb(512));
        if wx.add(beta_sig.mul(wy)) != receipt.lut_d1b_proofs[1].rem_leaf_eval {
            return Err("Sigmoid virtual LUT leaf weld failed".into());
        }
    }
    {
        let s_x = pull_d1b_eval(
            0,
            M0_SP_IN,
            z_sp[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let s_y = pull_d1b_eval(
            0,
            M0_SP_Q8,
            z_sp[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_sp[13]).mul(Ext10::ONE.sub(z_sp[14]));
        let pad_ind = Ext10::ONE.sub(p0);
        let wx = p0.mul(s_x);
        let wy = p0.mul(s_y).add(pad_ind.scale_bb(luts.sp_y_bb[16_384]));
        if wx.add(beta_sp.mul(wy)) != receipt.lut_d1b_proofs[2].rem_leaf_eval {
            return Err("Softplus virtual LUT leaf weld failed".into());
        }
    }
    {
        let u_x = pull_d1b_eval(
            1,
            M1_U_SM,
            z_en[..14].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let u_y = pull_d1b_eval(
            1,
            M1_E_SM_RAW,
            z_en[..14].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_x = pull_d1b_eval(
            0,
            M0_G_EXP,
            z_en[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let g_y = pull_d1b_eval(
            0,
            M0_ALPHA_Q12,
            z_en[..13].to_vec(),
            &mut d1b_cur,
            &mut online_claims,
        )?;
        let p0 = Ext10::ONE.sub(z_en[14]);
        let p1 = z_en[14].mul(Ext10::ONE.sub(z_en[13]));
        let pad_ind = z_en[14].mul(z_en[13]);
        let wx = p0.mul(u_x).add(p1.mul(g_x));
        let wy = p0.mul(u_y).add(p1.mul(g_y)).add(pad_ind.scale_bb(4096));
        if wx.add(beta_en.mul(wy)) != receipt.lut_d1b_proofs[3].rem_leaf_eval {
            return Err("ExpNeg virtual LUT leaf weld failed".into());
        }
    }
    {
        let rsq_srcs = [
            (1usize, 0usize, 1usize << 14),
            (2usize, 1usize << 14, 1usize << 11),
            (0usize, (1usize << 14) + (1usize << 11), 1usize << 10),
        ];
        let col_offs = [RGRP_POW4, RGRP_POW2, RGRP_HPOW2, RGRP_UMS, RGRP_RMLUT];
        let mut terms = Vec::with_capacity(15);
        let mut bp = Ext10::ONE;
        for &co in &col_offs {
            for &(grp, dst_off, len) in &rsq_srcs {
                let mv = len.trailing_zeros() as usize;
                let prefix = dst_off >> mv;
                let mut pref = bp;
                for (b, &zb) in z_rsq[mv..17].iter().enumerate() {
                    let bit = (prefix >> b) & 1;
                    pref = pref.mul(if bit == 1 { zb } else { Ext10::ONE.sub(zb) });
                }
                terms.push(LinearTermExt10::PointEval {
                    subtable: grp * RGRP_STRIDE + co,
                    point: z_rsq[..mv].to_vec(),
                    weight: pref,
                });
            }
            bp = bp.mul(beta_rsq);
        }
        let used = (1usize << 14) + (1usize << 11) + (1usize << 10);
        let pad_ind = Ext10::ONE.sub(eval_lt_const_mle(&z_rsq, used));
        online_claims[3].push(JointLinearClaimExt10 {
            terms,
            rhs: receipt.lut_d1b_proofs[4]
                .rem_leaf_eval
                .sub(beta_rsq.mul(pad_ind)),
        });
    }
    if d1b_cur != d1b_slice.len() {
        return Err("unused d1b_slice entries".into());
    }
    tr.absorb_ext10_slice(b"d1b_weld_evs", d1b_slice);

    // Clone `z_tr` at post-`D1b` state & replay lockstep 64-job `BlindedEinSumExt10` transcript.
    let mut z_tr = tr.clone();
    let base_z_oracle = z_tr.oracle_calls();
    tr.record_parallel_squeeze_turn(0);

    let mut all_64_prfs: Vec<&BlindedEinSumExt10Proof> = Vec::with_capacity(64);
    for wp in &receipt.weight_matmul_proofs {
        all_64_prfs.push(&wp.prf);
    }
    for ip in &receipt.pub_ind_proofs {
        all_64_prfs.push(ip);
    }
    for sp in &receipt.sec_sec_proofs {
        all_64_prfs.push(&sp.prf);
    }
    let pre_einsum = replay_lockstep_einsum_transcript_ext10(init_slice, &all_64_prfs, &mut tr);
    let mut ein_cur = 0usize;

    let mut init_cur = 0usize;
    let mut term_cur = 0usize;
    let next_init_raw = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= init_slice.len() {
            return Err("init_slice underflow".into());
        }
        let v = init_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let next_term_raw = |cur: &mut usize| -> Result<Ext10, String> {
        if *cur >= term_slice.len() {
            return Err("term_slice underflow".into());
        }
        let v = term_slice[*cur];
        *cur += 1;
        Ok(v)
    };
    let pull_init_eval = |mat_id: usize,
                          st: usize,
                          pt: Vec<Ext10>,
                          cur: &mut usize,
                          onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_init_raw(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };
    let pull_term_eval = |mat_id: usize,
                          st: usize,
                          pt: Vec<Ext10>,
                          cur: &mut usize,
                          onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<Ext10, String> {
        let v = next_term_raw(cur)?;
        onl_cl[mat_id].push(JointLinearClaimExt10::point_eval(st, pt, v));
        Ok(v)
    };

    let check_ein = |claim: Ext10,
                     mu_s: usize,
                     kappa: usize,
                     z_s: &[Ext10],
                     prf: &BlindedEinSumExt10Proof,
                     ec: &mut usize|
     -> Result<(Ext10, Vec<Ext10>, Ext10), String> {
        let (rho, ref ch) = pre_einsum[*ec];
        *ec += 1;
        let term = verify_precomputed_einsum_ext10(claim, mu_s, kappa, z_s, prf, rho, ch)?;
        Ok((rho, ch.clone(), term))
    };

    // Step C: Verify all `19` `weight_matmul_proofs`:
    let gdn_ln1_slots: Vec<usize> = GDN_LAYER_INDICES.to_vec();
    let gqa_ln1_slots: Vec<usize> = GQA_LAYER_INDICES.to_vec();
    let mlp_ln2_slots: Vec<usize> = (0..NUM_LAYERS).map(|l| 32 + l).collect();
    #[allow(clippy::type_complexity)]
    let mm_jobs: [(
        &str,
        usize,
        usize,
        Option<&[usize]>,
        usize,
        usize,
        usize,
        usize,
        usize,
        usize,
        usize,
        u32,
        usize,
        usize,
    ); 13] = [
        (
            "wm_gdn_qkv",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_QKV,
            0,
            M0_QKV,
            M0_REM_QKV,
            10,
            13,
            5,
            512,
            GDN_QKV_DIM,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_z",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_Z,
            0,
            M0_Z_PROJ,
            M0_REM_Z,
            10,
            11,
            5,
            512,
            2048,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_b",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_B,
            0,
            M0_B_PROJ,
            M0_REM_B,
            10,
            4,
            5,
            512,
            16,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_a",
            3,
            RGRP_YOUT,
            Some(&gdn_ln1_slots),
            WST_GDN_A,
            0,
            M0_A_PROJ,
            M0_REM_A,
            10,
            4,
            5,
            512,
            16,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gdn_out",
            0,
            M0_GATED,
            None,
            WST_GDN_OUT,
            0,
            M0_ATTN_OUT,
            M0_REM_OUT,
            11,
            10,
            5,
            64,
            1024,
            NUM_GDN_LAYERS,
        ),
        (
            "wm_gqa_q",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_Q,
            1,
            M1_Q_RAW,
            M1_REM_Q,
            10,
            11,
            3,
            512,
            2048,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_gate",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_GATE,
            1,
            M1_GATE,
            M1_REM_GATE,
            10,
            11,
            3,
            512,
            2048,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_k",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_K,
            1,
            M1_K_RAW,
            M1_REM_K,
            10,
            9,
            3,
            512,
            512,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_v",
            3,
            RGRP_YOUT,
            Some(&gqa_ln1_slots),
            WST_GQA_V,
            1,
            M1_V_PROJ,
            M1_REM_V,
            10,
            9,
            3,
            512,
            512,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_gqa_o",
            1,
            M1_AO_G,
            None,
            WST_GQA_O,
            1,
            M1_ATTN_OUT,
            M1_REM_OUT,
            11,
            10,
            3,
            64,
            1024,
            NUM_GQA_LAYERS,
        ),
        (
            "wm_mlp_gate",
            3,
            RGRP_YOUT,
            Some(&mlp_ln2_slots),
            WST_MLP_GATE,
            2,
            M2_MLP_GATE,
            M2_REM_GATE,
            10,
            12,
            5,
            512,
            D_FF,
            NUM_LAYERS,
        ),
        (
            "wm_mlp_up",
            3,
            RGRP_YOUT,
            Some(&mlp_ln2_slots),
            WST_MLP_UP,
            2,
            M2_MLP_UP,
            M2_REM_UP,
            10,
            12,
            5,
            512,
            D_FF,
            NUM_LAYERS,
        ),
        (
            "wm_mlp_down",
            2,
            M2_SWIGLU,
            None,
            WST_MLP_DOWN,
            2,
            M2_MLP_OUT,
            M2_REM_MLPOUT,
            12,
            10,
            5,
            32,
            1024,
            NUM_LAYERS,
        ),
    ];

    for (
        wm_idx,
        &(
            spec,
            x_mat,
            x_st,
            x_lmap,
            wst,
            y_mat,
            y_st,
            rem_st,
            log_d,
            log_j,
            log_l,
            out_div,
            j_bound,
            l_bound,
        ),
    ) in mm_jobs.iter().enumerate()
    {
        let wp = &receipt.weight_matmul_proofs[wm_idx];
        let z_j = z_tr.squeeze_ext10_vec(b"mm_zj", log_j, true);
        let z_t = z_tr.squeeze_ext10_vec(b"mm_zt", LOG_SEQ, true);
        let z_l = z_tr.squeeze_ext10_vec(b"mm_zl", log_l, true);
        let y_pt = concat_pts(&[&z_j, &z_t, &z_l]);
        let y_ev = pull_init_eval(y_mat, y_st, y_pt.clone(), &mut init_cur, &mut online_claims)?;
        let r_ev = pull_init_eval(y_mat, rem_st, y_pt, &mut init_cur, &mut online_claims)?;
        let act = eval_lt_const_mle(&z_j, j_bound).mul(eval_lt_const_mle(&z_l, l_bound));
        let claim = y_ev
            .scale_bb(out_div)
            .add(r_ev)
            .sub(act.scale_bb(out_div / 2));

        let (rho, ch, term) = check_ein(claim, log_l, log_d, &z_l, &wp.prf, &mut ein_cur)?;
        let (r_l, r_d) = (&ch[..log_l], &ch[log_l..]);
        weight_claims.push(PublicWeightClaim24L::point_eval(
            wst,
            concat_pts(&[r_d, &z_j, r_l]),
            wp.weight_at_r,
        ));
        let (w_sum, w_at) = build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        let scale_x = eq_mle_ext10(&z_l, r_l).mul(wp.weight_at_r);

        if let Some(slot_map) = x_lmap {
            let x_val = next_term_raw(&mut term_cur)?;
            let eq_rl = build_eq_table_lsb_ext10(r_l);
            let mut x_terms = Vec::with_capacity(slot_map.len());
            for (li, &slot) in slot_map.iter().enumerate() {
                x_terms.push(LinearTermExt10::PointEval {
                    subtable: RGRP_YOUT,
                    point: concat_pts(&[r_d, &z_t, &bits_to_ext10(slot, 6)]),
                    weight: eq_rl[li],
                });
            }
            online_claims[3].push(JointLinearClaimExt10 {
                terms: x_terms,
                rhs: x_val,
            });
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale_x.mul(x_val)),
            ));
        } else if x_mat == 2 {
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                vec![LinearTermExt10::PointEval {
                    subtable: x_st,
                    point: concat_pts(&[r_d, &z_t, r_l]),
                    weight: scale_x,
                }],
                gm_limb_ids,
                &w_at,
                rho,
                term,
            ));
        } else {
            let xv = pull_term_eval(
                x_mat,
                x_st,
                concat_pts(&[r_d, &z_t, r_l]),
                &mut term_cur,
                &mut online_claims,
            )?;
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &w_at,
                rho,
                term.sub(scale_x.mul(xv)),
            ));
        }
    }

    // `wm_gdn_conv`:
    {
        let wp = &receipt.weight_matmul_proofs[13];
        let z_c = z_tr.squeeze_ext10_vec(b"conv_zc", 13, true);
        let z_t = z_tr.squeeze_ext10_vec(b"conv_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"conv_zg", 5, true);
        let pt_ctg = concat_pts(&[&z_c, &z_t, &z_g]);
        let cp_ev = pull_init_eval(
            0,
            M0_CONV_PRE,
            pt_ctg.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let rc_ev = pull_init_eval(0, M0_REM_CONV, pt_ctg, &mut init_cur, &mut online_claims)?;
        let act = eval_lt_const_mle(&z_c, GDN_QKV_DIM).mul(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS));
        let claim = cp_ev.scale_bb(512).add(rc_ev).sub(act.scale_bb(256));
        let z_cg = concat_pts(&[&z_c, &z_g]);
        let (rho, ch, term) = check_ein(claim, 18, 2, &z_cg, &wp.prf, &mut ein_cur)?;
        let (r_c, r_g, r_kw) = (&ch[..13], &ch[13..18], &ch[18..20]);
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_GDN_CONV,
            concat_pts(&[r_kw, r_c, r_g]),
            wp.weight_at_r,
        ));
        let l_at_r = next_term_raw(&mut term_cur)?;
        let eq_t = build_eq_table_lsb_ext10(&z_t);
        let eq_kw = build_eq_table_lsb_ext10(r_kw);
        let mut s_terms = Vec::with_capacity(16);
        for s in 0..16 {
            let mut wt = Ext10::ZERO;
            for kw in 0..4 {
                if s + 3 >= kw && s + 3 - kw < 16 {
                    wt = wt.add(eq_kw[kw].mul(eq_t[s + 3 - kw]));
                }
            }
            s_terms.push(LinearTermExt10::PointEval {
                subtable: M0_QKV,
                point: concat_pts(&[r_c, &bits_to_ext10(s, 4), r_g]),
                weight: wt,
            });
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: s_terms,
            rhs: l_at_r,
        });
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "wm_gdn_conv", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z_cg, &ch[..18])
                    .mul(l_at_r)
                    .mul(wp.weight_at_r),
            ),
        ));
    }

    // `wm_gdn_sp_alog`:
    {
        let wp = &receipt.weight_matmul_proofs[14];
        let z_h = z_tr.squeeze_ext10_vec(b"spa_zh", 4, true);
        let z_t = z_tr.squeeze_ext10_vec(b"spa_zt", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"spa_zg", 5, true);
        let pt13 = concat_pts(&[&z_h, &z_t, &z_g]);
        let ge_ev = pull_init_eval(0, M0_G_EXP, pt13.clone(), &mut init_cur, &mut online_claims)?;
        let rg_ev = pull_init_eval(0, M0_REM_GEXP, pt13, &mut init_cur, &mut online_claims)?;
        let claim = ge_ev
            .scale_bb(512)
            .add(rg_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(256));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 0, &z_hg, &wp.prf, &mut ein_cur)?;
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_GDN_ALOG,
            ch.clone(),
            wp.weight_at_r,
        ));
        let sp_ev = pull_term_eval(
            0,
            M0_SP_Q8,
            concat_pts(&[&ch[..4], &z_t, &ch[4..9]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "wm_gdn_sp_alog", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch).mul(sp_ev).mul(wp.weight_at_r)),
        ));
    }

    // `wm_lm_head` + `DIFF_ARGMAX` unique greedy argmax check:
    {
        let wp = &receipt.weight_matmul_proofs[15];
        let z_v = z_tr.squeeze_ext10_vec(b"lmh_zv", 18, true);
        let log_ev = pull_init_eval(2, M2_LOGITS, z_v.clone(), &mut init_cur, &mut online_claims)?;
        let rlog_ev = pull_init_eval(
            2,
            M2_REM_LOGITS,
            z_v.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let darg_ev = pull_init_eval(
            2,
            M2_DIFF_ARGMAX,
            z_v.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let vstar_bits = bits_to_ext10(receipt.emitted_next_token_id as usize, 18);
        let max_bb = Ext10::from_bb(bb_from_i64(receipt.claimed_max_logit as i64));
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2_LOGITS, vstar_bits, max_bb,
        ));

        let act_voc = eval_lt_const_mle(&z_v, VOCAB_SIZE);
        let lt_vstar = eval_lt_const_mle(&z_v, receipt.emitted_next_token_id as usize);
        let want_darg = max_bb.mul(act_voc).sub(log_ev).sub(lt_vstar);
        if darg_ev != want_darg {
            return Err("lm_head greedy argmax dominance equation failed".into());
        }

        let unscaled_claim = log_ev.scale_bb(512).add(rlog_ev).sub(act_voc.scale_bb(256));
        let claim = unscaled_claim.scale_bb(INV2_BB);
        let z_half = [Ext10::from_bb(INV2_BB)];
        let (rho, ch, term) = check_ein(claim, 1, 9, &z_half, &wp.prf, &mut ein_cur)?;
        weight_claims.push(PublicWeightClaim24L::point_eval(
            WST_EMBED,
            concat_pts(&[&ch, &z_v]),
            wp.weight_at_r,
        ));
        let t15_s24 = concat_pts(&[&ch, &bits_to_ext10(15, 4), &bits_to_ext10(24, 6)]);
        let x_ev = pull_term_eval(3, RGRP_YOUT, t15_s24, &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "wm_lm_head", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z_half, &ch[..1])
                    .mul(x_ev)
                    .mul(wp.weight_at_r),
            ),
        ));
    }

    // `wm_rms{0,1,2}_gain`:
    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let wp = &receipt.weight_matmul_proofs[16 + g_idx];
        let spec = ["wm_rms0_gain", "wm_rms1_gain", "wm_rms2_gain"][g_idx];
        let mf = cfg.log_d + cfg.m_row;
        let b = cfg.grp * RGRP_STRIDE;
        let z_full = z_tr.squeeze_ext10_vec(b"rmsg_zf", mf, true);
        let y_ev = pull_init_eval(
            3,
            b + RGRP_YOUT,
            z_full.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let ry_ev = pull_init_eval(
            3,
            b + RGRP_RY,
            z_full.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let act = eval_rms_group_act_mle(g_idx, &z_full[cfg.log_d..]);
        let gdiv = cfg.gain_div as u32;
        let claim = y_ev.scale_bb(gdiv).add(ry_ev).sub(act.scale_bb(gdiv / 2));
        let (rho, ch, term) = check_ein(claim, mf, 0, &z_full, &wp.prf, &mut ein_cur)?;
        let w_pt = match g_idx {
            0 => concat_pts(&[&ch[..10], &ch[14..20]]),
            1 => concat_pts(&[&ch[..7], &ch[15..21]]),
            _ => concat_pts(&[&ch[..8], &ch[8..12], &ch[16..19]]),
        };
        weight_claims.push(PublicWeightClaim24L::point_eval(
            cfg.wst_gain,
            w_pt,
            wp.weight_at_r,
        ));
        let u_ev = pull_term_eval(
            3,
            b + RGRP_UQ9,
            ch.clone(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            wp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_full, &ch).mul(u_ev).mul(wp.weight_at_r)),
        ));
    }

    // Step D: Verify all `16` `pub_ind_proofs`:
    let mut pi_idx = 0usize;
    // Without a subtable the witness value at the terminal point is returned, for the caller to bind.
    let mut verify_wit_pub = |spec: &str,
                              claim: Ext10,
                              wit_mat: usize,
                              wit_st: Option<usize>,
                              wit_pt_map: Option<WitPtMapFn>,
                              eval_pub_fn: &dyn Fn(&[Ext10]) -> Ext10,
                              z_s: Vec<Ext10>,
                              t_cur: &mut usize,
                              ec: &mut usize,
                              onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]|
     -> Result<(Vec<Ext10>, Ext10), String> {
        let prf = &receipt.pub_ind_proofs[pi_idx];
        pi_idx += 1;
        let m = z_s.len();
        let (rho, ch, term) = check_ein(claim, m, 0, &z_s, prf, ec)?;
        let p_at_r = eval_pub_fn(&ch);
        let (w_sum, w_at) = build_spec_weights(&gm_specs, spec, &ch);
        onl_cl[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            prf.gmask_sum,
        ));
        let scale = eq_mle_ext10(&z_s, &ch).mul(p_at_r);
        let mapped_pt = wit_pt_map.map_or_else(|| ch.clone(), |f| f(&ch));
        let mut custom_w = Ext10::ZERO;
        match wit_st {
            Some(subtable) if wit_mat == 2 => {
                onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    vec![LinearTermExt10::PointEval {
                        subtable,
                        point: mapped_pt,
                        weight: scale,
                    }],
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term,
                ));
            }
            Some(subtable) => {
                let wev = pull_term_eval(wit_mat, subtable, mapped_pt, t_cur, onl_cl)?;
                onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale.mul(wev)),
                ));
            }
            None => {
                custom_w = next_term_raw(t_cur)?;
                onl_cl[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                    Vec::new(),
                    gm_limb_ids,
                    &w_at,
                    rho,
                    term.sub(scale.mul(custom_w)),
                ));
            }
        }
        Ok((ch, custom_w))
    };

    let eval_bad_ge = |ch: &[Ext10]| -> Ext10 {
        Ext10::ONE.sub(
            eval_lt_const_mle(&ch[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[8..12],
                false,
            )),
        )
    };
    let eval_bad_gt = |ch: &[Ext10]| -> Ext10 {
        Ext10::ONE.sub(
            eval_lt_const_mle(&ch[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[8..12],
                true,
            )),
        )
    };
    let z_g1 = z_tr.squeeze_ext10_vec(b"pi_zg1", 17, true);
    verify_wit_pub(
        "pi_gdn_gamma_zc",
        Ext10::ZERO,
        0,
        Some(M0_GAMMA),
        None,
        &eval_bad_ge,
        z_g1,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;
    let z_g2 = z_tr.squeeze_ext10_vec(b"pi_zg2", 17, true);
    verify_wit_pub(
        "pi_gdn_lwy_slt",
        Ext10::ZERO,
        0,
        Some(M0_L_WY),
        None,
        &eval_bad_gt,
        z_g2,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;
    let z_g3 = z_tr.squeeze_ext10_vec(b"pi_zg3", 17, true);
    verify_wit_pub(
        "pi_gdn_awy_ut",
        Ext10::ZERO,
        0,
        Some(M0_A_WY),
        None,
        &eval_bad_ge,
        z_g3,
        &mut term_cur,
        &mut ein_cur,
        &mut online_claims,
    )?;

    {
        let b2 = 2 * RGRP_STRIDE;
        let z_rq = z_tr.squeeze_ext10_vec(b"rope_zq", 18, true);
        let qhr_ev = pull_init_eval(1, M1_QH_R, z_rq.clone(), &mut init_cur, &mut online_claims)?;
        let rrq_ev = pull_init_eval(
            1,
            M1_REM_ROPE_Q,
            z_rq.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let cl_qd = next_init_raw(&mut init_cur)?;
        let tot_q = qhr_ev
            .scale_bb(4096)
            .add(rrq_ev)
            .sub(eval_lt_const_mle(&z_rq[15..18], NUM_GQA_LAYERS).scale_bb(2048));
        let cl_qc = tot_q.sub(cl_qd);
        fn map_q18_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        fn map_q18_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &ch[8..11],
                &[Ext10::ZERO],
                &ch[11..15],
                &ch[15..18],
            ])
        }
        let eval_rdiag18 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[15..18], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_diag_bb,
                &concat_pts(&[&ch[..8], &ch[11..15]]),
            ))
        };
        let eval_rcross18 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[15..18], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_cross_bb,
                &concat_pts(&[&ch[..8], &ch[11..15]]),
            ))
        };
        verify_wit_pub(
            "pi_gqa_rope_q_diag",
            cl_qd,
            3,
            Some(b2 + RGRP_YOUT),
            Some(map_q18_to_rms),
            &eval_rdiag18,
            z_rq.clone(),
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        verify_wit_pub(
            "pi_gqa_rope_q_cross",
            cl_qc,
            3,
            Some(b2 + RGRP_YOUT),
            Some(map_q18_swap_to_rms),
            &eval_rcross18,
            z_rq,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let z_rk = z_tr.squeeze_ext10_vec(b"rope_zk", 16, true);
        let khr_ev = pull_init_eval(1, M1_KH_R, z_rk.clone(), &mut init_cur, &mut online_claims)?;
        let rrk_ev = pull_init_eval(
            1,
            M1_REM_ROPE_K,
            z_rk.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let cl_kd = next_init_raw(&mut init_cur)?;
        let tot_k = khr_ev
            .scale_bb(4096)
            .add(rrk_ev)
            .sub(eval_lt_const_mle(&z_rk[13..16], NUM_GQA_LAYERS).scale_bb(2048));
        let cl_kc = tot_k.sub(cl_kd);
        fn map_k16_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        fn map_k16_swap_to_rms(ch: &[Ext10]) -> Vec<Ext10> {
            concat_pts(&[
                &ch[..5],
                &[Ext10::ONE.sub(ch[5])],
                &ch[6..8],
                &[ch[8], Ext10::ZERO, Ext10::ZERO, Ext10::ONE],
                &ch[9..13],
                &ch[13..16],
            ])
        }
        let eval_rdiag16 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[13..16], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_diag_bb,
                &concat_pts(&[&ch[..8], &ch[9..13]]),
            ))
        };
        let eval_rcross16 = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[13..16], NUM_GQA_LAYERS).mul(mle_eval_bb_at_ext10(
                &luts.rope_cross_bb,
                &concat_pts(&[&ch[..8], &ch[9..13]]),
            ))
        };
        verify_wit_pub(
            "pi_gqa_rope_k_diag",
            cl_kd,
            3,
            Some(b2 + RGRP_YOUT),
            Some(map_k16_to_rms),
            &eval_rdiag16,
            z_rk.clone(),
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        verify_wit_pub(
            "pi_gqa_rope_k_cross",
            cl_kc,
            3,
            Some(b2 + RGRP_YOUT),
            Some(map_k16_swap_to_rms),
            &eval_rcross16,
            z_rk,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
    }

    {
        let eval_caus = |ch: &[Ext10]| -> Ext10 {
            eval_lt_const_mle(&ch[11..14], NUM_GQA_LAYERS).mul(eval_cmp_ij_mle(
                &ch[4..8],
                &ch[..4],
                false,
            ))
        };
        let eval_non_caus = |ch: &[Ext10]| -> Ext10 { Ext10::ONE.sub(eval_caus(ch)) };
        let zc1 = z_tr.squeeze_ext10_vec(b"gqa_zc1", 14, true);
        verify_wit_pub(
            "pi_gqa_sc_caus",
            Ext10::ZERO,
            1,
            Some(M1_SC_Q8),
            None,
            &eval_non_caus,
            zc1,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        let zc2 = z_tr.squeeze_ext10_vec(b"gqa_zc2", 14, true);
        verify_wit_pub(
            "pi_gqa_sel_caus",
            Ext10::ZERO,
            1,
            Some(M1_SEL_MAX),
            None,
            &eval_non_caus,
            zc2,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc3 = z_tr.squeeze_ext10_vec(b"gqa_zc3", 14, true);
        let usm_ev = pull_init_eval(1, M1_U_SM, zc3.clone(), &mut init_cur, &mut online_claims)?;
        let (ch3, wr3) = verify_wit_pub(
            "pi_gqa_usm_caus",
            usm_ev,
            1,
            None,
            None,
            &eval_caus,
            zc3,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_M_MAX,
                    point: ch3[4..].to_vec(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_SC_Q8,
                    point: ch3,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr3,
        });

        let zc4 = z_tr.squeeze_ext10_vec(b"gqa_zc4", 14, true);
        let esm_ev = pull_init_eval(1, M1_E_SM, zc4.clone(), &mut init_cur, &mut online_claims)?;
        verify_wit_pub(
            "pi_gqa_esm_caus",
            esm_ev,
            1,
            Some(M1_E_SM_RAW),
            None,
            &eval_caus,
            zc4,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc5 = z_tr.squeeze_ext10_vec(b"gqa_zc5", 14, true);
        verify_wit_pub(
            "pi_gqa_psm_caus",
            Ext10::ZERO,
            1,
            Some(M1_P_SM),
            None,
            &eval_non_caus,
            zc5,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;

        let zc6 = z_tr.squeeze_ext10_vec(b"gqa_zc6", 14, true);
        let dpsm_ev = pull_init_eval(
            1,
            M1_DIFF_PSM,
            zc6.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let (ch6, wr6) = verify_wit_pub(
            "pi_gqa_dpsm_caus",
            dpsm_ev,
            1,
            None,
            None,
            &eval_caus,
            zc6,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: ch6[4..].to_vec(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_REM_PSM,
                    point: ch6,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr6.add(Ext10::ONE),
        });
    }

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let spec = ["pi_rms0_dnorm", "pi_rms1_dnorm", "pi_rms2_dnorm"][g_idx];
        let b = cfg.grp * RGRP_STRIDE;
        let zr = z_tr.squeeze_ext10_vec(b"rmsdn_zr", cfg.m_row, true);
        let dn_ev = pull_init_eval(
            3,
            b + RGRP_DIFF_NORM,
            zr.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let eval_act = |ch: &[Ext10]| -> Ext10 { eval_rms_group_act_mle(g_idx, ch) };
        let (chr, wr) = verify_wit_pub(
            spec,
            dn_ev,
            3,
            None,
            None,
            &eval_act,
            zr,
            &mut term_cur,
            &mut ein_cur,
            &mut online_claims,
        )?;
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_POW4,
                    point: chr.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RNORM,
                    point: chr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: wr.add(Ext10::ONE),
        });
    }

    // Step E: Verify all `29` `sec_sec_proofs`:
    let mut ss_idx = 0usize;
    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"gmrec_z", 17, true);
        let gm_ev = pull_init_eval(0, M0_GAMMA, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rgm_ev = pull_init_eval(
            0,
            M0_REM_GAMMA,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let g_act = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS);
        let i_diag = g_act.mul(eq_mle_ext10(&z17[4..8], &z17[8..12]));
        let i_gt = g_act.mul(eval_cmp_ij_mle(&z17[4..8], &z17[8..12], true));
        let claim = gm_ev
            .sub(i_diag.scale_bb(512))
            .scale_bb(4096)
            .add(rgm_ev)
            .sub(i_gt.scale_bb(2048));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
        let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
        let mut terms_gp = Vec::with_capacity(120);
        for (j, &eq_j_val) in eq_j.iter().enumerate() {
            for ip in j..15 {
                terms_gp.push(LinearTermExt10::PointEval {
                    subtable: M0_GAMMA,
                    point: concat_pts(&[
                        &ch[..4],
                        &bits_to_ext10(ip, 4),
                        &bits_to_ext10(j, 4),
                        &ch[12..17],
                    ]),
                    weight: eq_i[ip + 1].mul(eq_j_val),
                });
            }
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: terms_gp,
            rhs: sp.left_at_r,
        });
        let al_ev = pull_term_eval(
            0,
            M0_ALPHA_Q12,
            concat_pts(&[&ch[..8], &ch[12..17]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_gamma_rec", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(al_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_h = z_tr.squeeze_ext10_vec(b"dkk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dkk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dkk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dkk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dkk_ev = pull_init_eval(0, M0_DKK, pt17.clone(), &mut init_cur, &mut online_claims)?;
        let rdkk_ev = pull_init_eval(0, M0_REM_DKK, pt17, &mut init_cur, &mut online_claims)?;
        let claim = dkk_ev
            .scale_bb(512)
            .add(rdkk_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(256));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 7, &z_hg, &sp.prf, &mut ein_cur)?;
        let r_val = next_term_raw(&mut term_cur)?;
        let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
        let eq_rg = build_eq_table_lsb_ext10(r_g);
        let b1 = RGRP_STRIDE;
        let mut t_i = Vec::with_capacity(18);
        let mut t_j = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            let gkb = bits_to_ext10(3 * g + 1, 6);
            t_i.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_i, &gkb]),
                weight: eq_rg_g,
            });
            t_j.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_j, &gkb]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_i,
            rhs: sp.left_at_r,
        });
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_j,
            rhs: r_val,
        });
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_dkk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(r_val)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"bg_z", 17, true);
        let bg_ev = pull_init_eval(0, M0_BG, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rbg_ev = pull_init_eval(0, M0_REM_BG, z17.clone(), &mut init_cur, &mut online_claims)?;
        let claim = bg_ev
            .scale_bb(1024)
            .add(rbg_ev)
            .sub(eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).scale_bb(512));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let b_ev = pull_term_eval(
            0,
            M0_BETA_Q10,
            concat_pts(&[&ch[..8], &ch[12..17]]),
            &mut term_cur,
            &mut online_claims,
        )?;
        if sp.left_at_r != b_ev {
            return Err("ss_gdn_bg left_at_r mismatch".into());
        }
        let gm_ev = pull_term_eval(0, M0_GAMMA, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_bg", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(gm_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"lwy_z", 17, true);
        let lwy_ev = pull_init_eval(0, M0_L_WY, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rlwy_ev = pull_init_eval(
            0,
            M0_REM_LWY,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let i_gt = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
            &z17[4..8],
            &z17[8..12],
            true,
        ));
        let claim = lwy_ev.scale_bb(512).add(rlwy_ev).sub(i_gt.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let eq_i = build_eq_table_lsb_ext10(&ch[4..8]);
        let eq_j = build_eq_table_lsb_ext10(&ch[8..12]);
        let mut dkk_terms = Vec::with_capacity(120);
        for (j, &eq_j_val) in eq_j.iter().enumerate() {
            for (i, &eq_i_val) in eq_i.iter().enumerate().skip(j + 1) {
                dkk_terms.push(LinearTermExt10::PointEval {
                    subtable: M0_DKK,
                    point: concat_pts(&[
                        &ch[..4],
                        &bits_to_ext10(i, 4),
                        &bits_to_ext10(j, 4),
                        &ch[12..17],
                    ]),
                    weight: eq_i_val.mul(eq_j_val),
                });
            }
        }
        online_claims[0].push(JointLinearClaimExt10 {
            terms: dkk_terms,
            rhs: sp.left_at_r,
        });
        let bg_ev = pull_term_eval(0, M0_BG, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_lwy", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(bg_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_h = z_tr.squeeze_ext10_vec(b"dqk_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"dqk_zi", 4, true);
        let z_j = z_tr.squeeze_ext10_vec(b"dqk_zj", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"dqk_zg", 5, true);
        let pt17 = concat_pts(&[&z_h, &z_i, &z_j, &z_g]);
        let dqk_ev = pull_init_eval(0, M0_DQK, pt17.clone(), &mut init_cur, &mut online_claims)?;
        let rdqk_ev = pull_init_eval(0, M0_REM_DQK, pt17, &mut init_cur, &mut online_claims)?;
        let claim = dqk_ev
            .scale_bb(724)
            .add(rdqk_ev)
            .sub(eval_lt_const_mle(&z_g, NUM_GDN_LAYERS).scale_bb(362));
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 7, &z_hg, &sp.prf, &mut ein_cur)?;
        let r_val = next_term_raw(&mut term_cur)?;
        let (r_h, r_g, r_d) = (&ch[..4], &ch[4..9], &ch[9..16]);
        let eq_rg = build_eq_table_lsb_ext10(r_g);
        let b1 = RGRP_STRIDE;
        let mut t_i = Vec::with_capacity(18);
        let mut t_j = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            t_i.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_i, &bits_to_ext10(3 * g, 6)]),
                weight: eq_rg_g,
            });
            t_j.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[r_d, r_h, &z_j, &bits_to_ext10(3 * g + 1, 6)]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_i,
            rhs: sp.left_at_r,
        });
        online_claims[3].push(JointLinearClaimExt10 {
            terms: t_j,
            rhs: r_val,
        });
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_dqk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(r_val)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z17 = z_tr.squeeze_ext10_vec(b"awy_z", 17, true);
        let awy_ev = pull_init_eval(0, M0_A_WY, z17.clone(), &mut init_cur, &mut online_claims)?;
        let rawy_ev = pull_init_eval(
            0,
            M0_REM_AWY,
            z17.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let i_ge = eval_lt_const_mle(&z17[12..17], NUM_GDN_LAYERS).mul(eval_cmp_ij_mle(
            &z17[4..8],
            &z17[8..12],
            false,
        ));
        let claim = awy_ev.scale_bb(512).add(rawy_ev).sub(i_ge.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 17, 0, &z17, &sp.prf, &mut ein_cur)?;
        let dqk_ev = pull_term_eval(0, M0_DQK, ch.clone(), &mut term_cur, &mut online_claims)?;
        if sp.left_at_r != dqk_ev {
            return Err("ss_gdn_awy left_at_r mismatch".into());
        }
        let gm_ev = pull_term_eval(0, M0_GAMMA, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_awy", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z17, &ch).mul(sp.left_at_r).mul(gm_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z20 = z_tr.squeeze_ext10_vec(b"vb_z", 20, true);
        let vb_ev = pull_init_eval(0, M0_V_BETA, z20.clone(), &mut init_cur, &mut online_claims)?;
        let rvb_ev = pull_init_eval(
            0,
            M0_REM_VBETA,
            z20.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = vb_ev
            .scale_bb(256)
            .add(rvb_ev)
            .sub(eval_lt_const_mle(&z20[15..20], NUM_GDN_LAYERS).scale_bb(128));
        let (rho, ch, term) = check_ein(claim, 20, 0, &z20, &sp.prf, &mut ein_cur)?;
        let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
        let b_terms: Vec<LinearTermExt10> = (0..NUM_GDN_LAYERS)
            .map(|g| LinearTermExt10::PointEval {
                subtable: M0_BETA_Q10,
                point: concat_pts(&[&ch[7..15], &bits_to_ext10(g, 5)]),
                weight: eq_rg[g],
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: b_terms,
            rhs: sp.left_at_r,
        });
        let vr_pt = concat_pts(&[&ch[..11], &[Ext10::ZERO, Ext10::ONE], &ch[11..20]]);
        let vr_ev = pull_term_eval(0, M0_CONV_SILU, vr_pt, &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_vbeta", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z20, &ch).mul(sp.left_at_r).mul(vr_ev)),
        ));
    }

    for (spec, mat_st, out_st, rem_st, is_solve) in [
        ("ss_gdn_uwy_solve", M0_L_WY, M0_U_WY, M0_REM_UWY, true),
        ("ss_gdn_ywy_read", M0_A_WY, M0_Y_WY, M0_REM_YWY, false),
    ] {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_d = z_tr.squeeze_ext10_vec(b"wy_zd", 7, true);
        let z_h = z_tr.squeeze_ext10_vec(b"wy_zh", 4, true);
        let z_i = z_tr.squeeze_ext10_vec(b"wy_zi", 4, true);
        let z_g = z_tr.squeeze_ext10_vec(b"wy_zg", 5, true);
        let pt20 = concat_pts(&[&z_d, &z_h, &z_i, &z_g]);
        let g_act = eval_lt_const_mle(&z_g, NUM_GDN_LAYERS);
        let claim = if is_solve {
            let vb_ev = pull_init_eval(
                0,
                M0_V_BETA,
                pt20.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let uw_ev = pull_init_eval(0, out_st, pt20.clone(), &mut init_cur, &mut online_claims)?;
            let rw_ev = pull_init_eval(0, rem_st, pt20, &mut init_cur, &mut online_claims)?;
            vb_ev
                .sub(uw_ev)
                .scale_bb(512)
                .add(g_act.scale_bb(256))
                .sub(rw_ev)
        } else {
            let yw_ev = pull_init_eval(0, out_st, pt20.clone(), &mut init_cur, &mut online_claims)?;
            let ry_ev = pull_init_eval(0, rem_st, pt20, &mut init_cur, &mut online_claims)?;
            yw_ev.scale_bb(1024).add(ry_ev).sub(g_act.scale_bb(512))
        };
        let z_hg = concat_pts(&[&z_h, &z_g]);
        let (rho, ch, term) = check_ein(claim, 9, 4, &z_hg, &sp.prf, &mut ein_cur)?;
        let (r_h, r_g, r_j) = (&ch[..4], &ch[4..9], &ch[9..13]);
        online_claims[0].push(JointLinearClaimExt10::point_eval(
            mat_st,
            concat_pts(&[r_h, &z_i, r_j, r_g]),
            sp.left_at_r,
        ));
        let u_ev = pull_term_eval(
            0,
            M0_U_WY,
            concat_pts(&[&z_d, r_h, r_j, r_g]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, spec, &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z_hg, &ch[..9]).mul(sp.left_at_r).mul(u_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z20 = z_tr.squeeze_ext10_vec(b"gg_z", 20, true);
        let gt_ev = pull_init_eval(0, M0_GATED, z20.clone(), &mut init_cur, &mut online_claims)?;
        let rgt_ev = pull_init_eval(
            0,
            M0_REM_GATED,
            z20.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = gt_ev
            .scale_bb(256)
            .add(rgt_ev)
            .sub(eval_lt_const_mle(&z20[15..20], NUM_GDN_LAYERS).scale_bb(128));
        let (rho, ch, term) = check_ein(claim, 20, 0, &z20, &sp.prf, &mut ein_cur)?;
        let eq_rg = build_eq_table_lsb_ext10(&ch[15..20]);
        let b1 = RGRP_STRIDE;
        let mut yn_terms = Vec::with_capacity(18);
        for (g, &eq_rg_g) in eq_rg[..NUM_GDN_LAYERS].iter().enumerate() {
            yn_terms.push(LinearTermExt10::PointEval {
                subtable: b1 + RGRP_YOUT,
                point: concat_pts(&[&ch[..15], &bits_to_ext10(3 * g + 2, 6)]),
                weight: eq_rg_g,
            });
        }
        online_claims[3].push(JointLinearClaimExt10 {
            terms: yn_terms,
            rhs: sp.left_at_r,
        });
        let zs_ev = pull_term_eval(0, M0_Z_SILU, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gdn_gated", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z20, &ch).mul(sp.left_at_r).mul(zs_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_tj = z_tr.squeeze_ext10_vec(b"qk_ztj", 4, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"qk_zti", 4, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"qk_zhq", 3, true);
        let z_q = z_tr.squeeze_ext10_vec(b"qk_zq", 3, true);
        let pt14 = concat_pts(&[&z_tj, &z_ti, &z_hq, &z_q]);
        let sc_ev = pull_init_eval(1, M1_SC_Q8, pt14.clone(), &mut init_cur, &mut online_claims)?;
        let rsc_ev = pull_init_eval(1, M1_REM_SC, pt14, &mut init_cur, &mut online_claims)?;
        let i_caus =
            eval_lt_const_mle(&z_q, NUM_GQA_LAYERS).mul(eval_cmp_ij_mle(&z_ti, &z_tj, false));
        let claim = sc_ev.scale_bb(64).add(rsc_ev).sub(i_caus.scale_bb(32));
        let z10 = concat_pts(&[&z_ti, &z_hq, &z_q]);
        let (rho, ch, term) = check_ein(claim, 10, 8, &z10, &sp.prf, &mut ein_cur)?;
        let (r_ti, r_hq, r_q, r_dh) = (&ch[..4], &ch[4..7], &ch[7..10], &ch[10..18]);
        let eq_tj = build_eq_table_lsb_ext10(&z_tj);
        let eq_rti = build_eq_table_lsb_ext10(r_ti);
        let eq_rq = build_eq_table_lsb_ext10(r_q);
        let mut k_terms = Vec::with_capacity(96);
        for (q, &eq_rq_q) in eq_rq[..NUM_GQA_LAYERS].iter().enumerate() {
            let q_bits = bits_to_ext10(q, 3);
            for tj in 0..16 {
                let mut sum_ti = Ext10::ZERO;
                for &eti in &eq_rti[tj..16] {
                    sum_ti = sum_ti.add(eti);
                }
                k_terms.push(LinearTermExt10::PointEval {
                    subtable: M1_KH_R,
                    point: concat_pts(&[r_dh, &[r_hq[2]], &bits_to_ext10(tj, 4), &q_bits]),
                    weight: eq_rq_q.mul(eq_tj[tj]).mul(sum_ti),
                });
            }
        }
        online_claims[1].push(JointLinearClaimExt10 {
            terms: k_terms,
            rhs: sp.left_at_r,
        });
        let q_ev = pull_term_eval(
            1,
            M1_QH_R,
            concat_pts(&[r_dh, r_hq, r_ti, r_q]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_qk", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z10, &ch[..10]).mul(sp.left_at_r).mul(q_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"selb_z", 14, true);
        let (rho, ch, term) = check_ein(Ext10::ZERO, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_SEL_MAX,
            ch.clone(),
            sp.left_at_r,
        ));
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_sel_bool", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z14, &ch)
                    .mul(sp.left_at_r)
                    .mul(Ext10::ONE.sub(sp.left_at_r)),
            ),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"selm_z", 14, true);
        let (rho, ch, term) = check_ein(Ext10::ZERO, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_SEL_MAX,
            ch.clone(),
            sp.left_at_r,
        ));
        let m_ev = pull_term_eval(
            1,
            M1_M_MAX,
            ch[4..].to_vec(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let sc_ev = pull_term_eval(1, M1_SC_Q8, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_sel_max", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(
                eq_mle_ext10(&z14, &ch)
                    .mul(sp.left_at_r)
                    .mul(m_ev.sub(sc_ev)),
            ),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z14 = z_tr.squeeze_ext10_vec(b"psmd_z", 14, true);
        let esm_ev = pull_init_eval(1, M1_E_SM, z14.clone(), &mut init_cur, &mut online_claims)?;
        let rpsm_ev = pull_init_eval(
            1,
            M1_REM_PSM,
            z14.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = esm_ev.scale_bb(2048).sub(rpsm_ev);
        let (rho, ch, term) = check_ein(claim, 14, 0, &z14, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_Z_SM,
            ch[4..].to_vec(),
            sp.left_at_r,
        ));
        let p_ev = pull_term_eval(1, M1_P_SM, ch.clone(), &mut term_cur, &mut online_claims)?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_psm_div", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z14, &ch).mul(sp.left_at_r).mul(p_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z_dh = z_tr.squeeze_ext10_vec(b"pv_zdh", 8, true);
        let z_hq = z_tr.squeeze_ext10_vec(b"pv_zhq", 3, true);
        let z_ti = z_tr.squeeze_ext10_vec(b"pv_zti", 4, true);
        let z_q = z_tr.squeeze_ext10_vec(b"pv_zq", 3, true);
        let pt18 = concat_pts(&[&z_dh, &z_hq, &z_ti, &z_q]);
        let aoh_ev = pull_init_eval(1, M1_AO_H, pt18.clone(), &mut init_cur, &mut online_claims)?;
        let raoh_ev = pull_init_eval(1, M1_REM_AOH, pt18, &mut init_cur, &mut online_claims)?;
        let claim = aoh_ev
            .scale_bb(2048)
            .add(raoh_ev)
            .sub(eval_lt_const_mle(&z_q, NUM_GQA_LAYERS).scale_bb(1024));
        let z6 = concat_pts(&[&z_hq, &z_q]);
        let (rho, ch, term) = check_ein(claim, 6, 4, &z6, &sp.prf, &mut ein_cur)?;
        let (r_hq, r_q, r_tj) = (&ch[..3], &ch[3..6], &ch[6..10]);
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_P_SM,
            concat_pts(&[r_tj, &z_ti, r_hq, r_q]),
            sp.left_at_r,
        ));
        let v_ev = pull_term_eval(
            1,
            M1_V_PROJ,
            concat_pts(&[&z_dh, &[r_hq[2]], r_tj, r_q]),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_pv", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z6, &ch[..6]).mul(sp.left_at_r).mul(v_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z18 = z_tr.squeeze_ext10_vec(b"aog_z", 18, true);
        let aog_ev = pull_init_eval(1, M1_AO_G, z18.clone(), &mut init_cur, &mut online_claims)?;
        let raog_ev = pull_init_eval(
            1,
            M1_REM_AOG,
            z18.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let claim = aog_ev
            .scale_bb(1024)
            .add(raog_ev)
            .sub(eval_lt_const_mle(&z18[15..18], NUM_GQA_LAYERS).scale_bb(512));
        let (rho, ch, term) = check_ein(claim, 18, 0, &z18, &sp.prf, &mut ein_cur)?;
        online_claims[1].push(JointLinearClaimExt10::point_eval(
            M1_AO_H,
            ch.clone(),
            sp.left_at_r,
        ));
        let sg_ev = pull_term_eval(
            1,
            M1_SIG_GATE,
            ch.clone(),
            &mut term_cur,
            &mut online_claims,
        )?;
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_gqa_aog", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            Vec::new(),
            gm_limb_ids,
            &w_at,
            rho,
            term.sub(eq_mle_ext10(&z18, &ch).mul(sp.left_at_r).mul(sg_ev)),
        ));
    }

    {
        let sp = &receipt.sec_sec_proofs[ss_idx];
        ss_idx += 1;
        let z21 = z_tr.squeeze_ext10_vec(b"swg_z", 21, true);
        let sw_ev = pull_init_eval(2, M2_SWIGLU, z21.clone(), &mut init_cur, &mut online_claims)?;
        let rsw_ev = pull_init_eval(
            2,
            M2_REM_SWIGLU,
            z21.clone(),
            &mut init_cur,
            &mut online_claims,
        )?;
        let act_mlp =
            eval_lt_const_mle(&z21[..12], D_FF).mul(eval_lt_const_mle(&z21[16..21], NUM_LAYERS));
        let claim = sw_ev.scale_bb(512).add(rsw_ev).sub(act_mlp.scale_bb(256));
        let (rho, ch, term) = check_ein(claim, 21, 0, &z21, &sp.prf, &mut ein_cur)?;
        online_claims[2].push(JointLinearClaimExt10::point_eval(
            M2_GATE_SILU,
            ch.clone(),
            sp.left_at_r,
        ));
        let (w_sum, w_at) = build_spec_weights(&gm_specs, "ss_mlp_swiglu", &ch);
        online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
            gm_limb_ids,
            &w_sum,
            sp.prf.gmask_sum,
        ));
        online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
            vec![LinearTermExt10::PointEval {
                subtable: M2_MLP_UP,
                point: ch.clone(),
                weight: eq_mle_ext10(&z21, &ch).mul(sp.left_at_r),
            }],
            gm_limb_ids,
            &w_at,
            rho,
            term,
        ));
    }

    let discharge_rms_xin_ver =
        |g_idx: usize,
         pt: &[Ext10],
         expected_val: Ext10,
         onl_cl: &mut [Vec<JointLinearClaimExt10>; 4]| {
            match g_idx {
                0 => {
                    let s5 = pt[19];
                    let pt19 = pt[..19].to_vec();
                    onl_cl[2].push(JointLinearClaimExt10 {
                        terms: vec![
                            LinearTermExt10::PointEval {
                                subtable: M2_H_IN,
                                point: pt19.clone(),
                                weight: Ext10::ONE.sub(s5),
                            },
                            LinearTermExt10::PointEval {
                                subtable: M2_H_MID,
                                point: pt19,
                                weight: s5,
                            },
                        ],
                        rhs: expected_val,
                    });
                }
                1 => {
                    let eq_gk = build_eq_table_lsb_ext10(&pt[15..21]);
                    let mut terms = Vec::with_capacity(54);
                    let two = Ext10::from_bb(2);
                    for g in 0..18 {
                        let g_bits = bits_to_ext10(g, 5);
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_CONV_SILU,
                            point: concat_pts(&[
                                &pt[..11],
                                &[Ext10::ZERO, Ext10::ZERO],
                                &pt[11..15],
                                &g_bits,
                            ]),
                            weight: two.mul(eq_gk[3 * g]),
                        });
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_CONV_SILU,
                            point: concat_pts(&[
                                &pt[..11],
                                &[Ext10::ONE, Ext10::ZERO],
                                &pt[11..15],
                                &g_bits,
                            ]),
                            weight: two.mul(eq_gk[3 * g + 1]),
                        });
                        terms.push(LinearTermExt10::PointEval {
                            subtable: M0_Y_WY,
                            point: concat_pts(&[&pt[..15], &g_bits]),
                            weight: eq_gk[3 * g + 2],
                        });
                    }
                    onl_cl[0].push(JointLinearClaimExt10 {
                        terms,
                        rhs: expected_val,
                    });
                }
                _ => {
                    let two = Ext10::from_bb(2);
                    let (h1, h2, h3) = (pt[9], pt[10], pt[11]);
                    onl_cl[1].push(JointLinearClaimExt10 {
                        terms: vec![
                            LinearTermExt10::PointEval {
                                subtable: M1_Q_RAW,
                                point: concat_pts(&[&pt[..11], &pt[12..19]]),
                                weight: two.mul(Ext10::ONE.sub(h3)),
                            },
                            LinearTermExt10::PointEval {
                                subtable: M1_K_RAW,
                                point: concat_pts(&[&pt[..9], &pt[12..19]]),
                                weight: two.mul(h3).mul(Ext10::ONE.sub(h2)).mul(Ext10::ONE.sub(h1)),
                            },
                        ],
                        rhs: expected_val,
                    });
                }
            }
        };

    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let b = cfg.grp * RGRP_STRIDE;
        let mf = cfg.log_d + cfg.m_row;
        let mr = cfg.m_row;
        let specs = [
            ["ss_rms0_sq", "ss_rms0_p4u", "ss_rms0_p2r", "ss_rms0_xrho"],
            ["ss_rms1_sq", "ss_rms1_p4u", "ss_rms1_p2r", "ss_rms1_xrho"],
            ["ss_rms2_sq", "ss_rms2_p4u", "ss_rms2_p2r", "ss_rms2_xrho"],
        ][g_idx];

        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_sq = z_tr.squeeze_ext10_vec(b"rmssq_z", mf, true);
            let sqlo = pull_init_eval(
                3,
                b + RGRP_SQLO,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let sqhi = pull_init_eval(
                3,
                b + RGRP_SQHI,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rsq = pull_init_eval(
                3,
                b + RGRP_RSQ,
                z_sq.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = sqlo.add(sqhi.scale_bb(8192)).scale_bb(16).add(rsq);
            let (rho, ch, term) = check_ein(claim, mf, 0, &z_sq, &sp.prf, &mut ein_cur)?;
            discharge_rms_xin_ver(g_idx, &ch, sp.left_at_r, &mut online_claims);
            let (ws, wa) = build_spec_weights(&gm_specs, specs[0], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_sq, &ch).mul(sp.left_at_r).mul(sp.left_at_r)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_p4 = z_tr.squeeze_ext10_vec(b"rmsp4_z", mr, true);
            let mslo = pull_init_eval(
                3,
                b + RGRP_MS_LO,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let mshi = pull_init_eval(
                3,
                b + RGRP_MS_HI,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rn = pull_init_eval(
                3,
                b + RGRP_RNORM,
                z_p4.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = mslo.add(mshi.scale_bb(8192)).sub(rn);
            let (rho, ch, term) = check_ein(claim, mr, 0, &z_p4, &sp.prf, &mut ein_cur)?;
            online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW4,
                ch.clone(),
                sp.left_at_r,
            ));
            let um_ev = pull_term_eval(
                3,
                b + RGRP_UMS,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let (ws, wa) = build_spec_weights(&gm_specs, specs[1], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p4, &ch).mul(sp.left_at_r).mul(um_ev)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_p2 = z_tr.squeeze_ext10_vec(b"rmsp2_z", mr, true);
            let rm_ev = pull_init_eval(
                3,
                b + RGRP_RMLUT,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let hp_ev = pull_init_eval(
                3,
                b + RGRP_HPOW2,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let rr_ev = pull_init_eval(
                3,
                b + RGRP_RRHO,
                z_p2.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let claim = rm_ev.add(hp_ev).sub(rr_ev);
            let (rho, ch, term) = check_ein(claim, mr, 0, &z_p2, &sp.prf, &mut ein_cur)?;
            online_claims[3].push(JointLinearClaimExt10::point_eval(
                b + RGRP_POW2,
                ch.clone(),
                sp.left_at_r,
            ));
            let rlo = pull_term_eval(
                3,
                b + RGRP_RHO_LO,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rhi = pull_term_eval(
                3,
                b + RGRP_RHO_HI,
                ch.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rho_ev = rlo.add(rhi.scale_bb(4096));
            let (ws, wa) = build_spec_weights(&gm_specs, specs[2], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_p2, &ch).mul(sp.left_at_r).mul(rho_ev)),
            ));
        }
        {
            let sp = &receipt.sec_sec_proofs[ss_idx];
            ss_idx += 1;
            let z_xr = z_tr.squeeze_ext10_vec(b"rmsxr_z", mf, true);
            let uq_ev = pull_init_eval(
                3,
                b + RGRP_UQ9,
                z_xr.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let ru_ev = pull_init_eval(
                3,
                b + RGRP_RU,
                z_xr.clone(),
                &mut init_cur,
                &mut online_claims,
            )?;
            let act_r = eval_rms_group_act_mle(g_idx, &z_xr[cfg.log_d..]);
            let claim = uq_ev.scale_bb(2048).add(ru_ev).sub(act_r.scale_bb(1024));
            let (rho, ch, term) = check_ein(claim, mf, 0, &z_xr, &sp.prf, &mut ein_cur)?;
            discharge_rms_xin_ver(g_idx, &ch, sp.left_at_r, &mut online_claims);
            let r_row_pt = ch[cfg.log_d..].to_vec();
            let rlo = pull_term_eval(
                3,
                b + RGRP_RHO_LO,
                r_row_pt.clone(),
                &mut term_cur,
                &mut online_claims,
            )?;
            let rhi = pull_term_eval(
                3,
                b + RGRP_RHO_HI,
                r_row_pt,
                &mut term_cur,
                &mut online_claims,
            )?;
            let rho_ev = rlo.add(rhi.scale_bb(4096));
            let (ws, wa) = build_spec_weights(&gm_specs, specs[3], &ch);
            online_claims[2].push(JointLinearClaimExt10::gmask_sum_claim(
                gm_limb_ids,
                &ws,
                sp.prf.gmask_sum,
            ));
            online_claims[2].push(JointLinearClaimExt10::hvzk_terminal_weld(
                Vec::new(),
                gm_limb_ids,
                &wa,
                rho,
                term.sub(eq_mle_ext10(&z_xr, &ch).mul(sp.left_at_r).mul(rho_ev)),
            ));
        }
    }
    debug_assert_eq!(ss_idx, 29);
    debug_assert_eq!(ein_cur, 64);

    // Step F: Direct Zero-Round Linear Welds:
    {
        let z_dt = z_tr.squeeze_ext10_vec(b"emb_zdt", 14, true);
        let h0_ev = pull_init_eval(
            2,
            M2_H_CARRY,
            concat_pts(&[&z_dt, &bits_to_ext10(0, 5)]),
            &mut init_cur,
            &mut online_claims,
        )?;
        let eq_t = build_eq_table_lsb_ext10(&z_dt[10..14]);
        let scale_emb_bb = Ext10::from_bb((S_RES / S_W) as u32);
        let mut emb_terms = Vec::with_capacity(16);
        for (t, &tid) in receipt.prompt_tokens.iter().enumerate() {
            emb_terms.push((
                WST_EMBED,
                concat_pts(&[&z_dt[..10], &bits_to_ext10(tid as usize, 18)]),
                scale_emb_bb.mul(eq_t[t]),
            ));
        }
        weight_claims.push(PublicWeightClaim24L {
            terms: emb_terms,
            rhs: h0_ev,
        });
    }
    {
        let z_pad = z_tr.squeeze_ext10_vec(b"pad_zdt", 14, true);
        let g_pad = z_tr.squeeze_ext10(b"pad_gam", true);
        let mut terms_pad = Vec::with_capacity(22);
        let mut gp = Ext10::ONE;
        for b_idx in 25..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(b_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_IN,
                point: pt.clone(),
                weight: gp,
            });
            gp = gp.mul(g_pad);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        for l_idx in 24..32 {
            let pt = concat_pts(&[&z_pad, &bits_to_ext10(l_idx, 5)]);
            terms_pad.push(LinearTermExt10::PointEval {
                subtable: M2_H_MID,
                point: pt,
                weight: gp,
            });
            gp = gp.mul(g_pad);
        }
        online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_pad,
            rhs: Ext10::ZERO,
        });
    }
    {
        let z_weld = z_tr.squeeze_ext10_vec(b"xlayer_zweld", 19, true);
        online_claims[2].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M2_H_IN,
                    point: z_weld.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M2_H_CARRY,
                    point: z_weld,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
    }
    {
        let z_r1 = z_tr.squeeze_ext10_vec(b"res1_z", 19, true);
        let hm_ev = pull_init_eval(2, M2_H_MID, z_r1.clone(), &mut init_cur, &mut online_claims)?;
        let eq_zl = build_eq_table_lsb_ext10(&z_r1[14..19]);

        let hin_val = next_init_raw(&mut init_cur)?;
        let hin_terms: Vec<LinearTermExt10> = (0..24)
            .map(|l| LinearTermExt10::PointEval {
                subtable: M2_H_IN,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(l, 5)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[2].push(JointLinearClaimExt10 {
            terms: hin_terms,
            rhs: hin_val,
        });

        let gdn_val = next_init_raw(&mut init_cur)?;
        let gdn_terms: Vec<LinearTermExt10> = GDN_LAYER_INDICES
            .iter()
            .enumerate()
            .map(|(g, &l)| LinearTermExt10::PointEval {
                subtable: M0_ATTN_OUT,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(g, 5)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: gdn_terms,
            rhs: gdn_val,
        });

        let gqa_val = next_init_raw(&mut init_cur)?;
        let gqa_terms: Vec<LinearTermExt10> = GQA_LAYER_INDICES
            .iter()
            .enumerate()
            .map(|(q, &l)| LinearTermExt10::PointEval {
                subtable: M1_ATTN_OUT,
                point: concat_pts(&[&z_r1[..14], &bits_to_ext10(q, 3)]),
                weight: eq_zl[l],
            })
            .collect();
        online_claims[1].push(JointLinearClaimExt10 {
            terms: gqa_terms,
            rhs: gqa_val,
        });

        if hm_ev != hin_val.add(gdn_val).add(gqa_val) {
            return Err("layer residual add h_mid == h_in + attn_out failed".into());
        }
    }
    {
        let z_r2 = z_tr.squeeze_ext10_vec(b"res2_z", 19, true);
        let eq_zl = build_eq_table_lsb_ext10(&z_r2[14..19]);
        let mut terms_r2 = Vec::with_capacity(26);
        for (l, &eq_l) in eq_zl[..24].iter().enumerate() {
            terms_r2.push(LinearTermExt10::PointEval {
                subtable: M2_H_CARRY,
                point: concat_pts(&[&z_r2[..14], &bits_to_ext10(l + 1, 5)]),
                weight: eq_l,
            });
        }
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_H_MID,
            point: z_r2.clone(),
            weight: Ext10::ONE.neg(),
        });
        terms_r2.push(LinearTermExt10::PointEval {
            subtable: M2_MLP_OUT,
            point: z_r2,
            weight: Ext10::ONE.neg(),
        });
        online_claims[2].push(JointLinearClaimExt10 {
            terms: terms_r2,
            rhs: Ext10::ZERO,
        });
    }
    let half_ext = Ext10::from_bb(INV2_BB);
    for (g_idx, cfg) in RMS_CFGS.iter().enumerate() {
        let b = cfg.grp * RGRP_STRIDE;
        let mb = cfg.log_d - 4 + cfg.m_row;
        let mr = cfg.m_row;
        let n_blk = 1u32 << (cfg.log_d - 4);
        let div_ms = (1u32 << cfg.log_d) / 32;

        let z_kr = z_tr.squeeze_ext10_vec(b"rmsb_z", mb, true);
        let z_sq_half = concat_pts(&[&[half_ext; 4], &z_kr]);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQLO,
                    point: z_sq_half.clone(),
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_SQHI,
                    point: z_sq_half,
                    weight: Ext10::from_bb(16 * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_kr.clone(),
                    weight: Ext10::from_bb(32 * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RB128,
                    point: z_kr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });

        let z_ms = z_tr.squeeze_ext10_vec(b"rmsms_z", mr, true);
        let halfs_k = vec![half_ext; cfg.log_d - 4];
        let z_b_half = concat_pts(&[&halfs_k, &z_ms]);
        let act_r = eval_rms_group_act_mle(g_idx, &z_ms);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_LO,
                    point: z_b_half.clone(),
                    weight: Ext10::from_bb(n_blk),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_B128_HI,
                    point: z_b_half,
                    weight: Ext10::from_bb(n_blk * 8192),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_LO,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_MS_HI,
                    point: z_ms.clone(),
                    weight: Ext10::from_bb(div_ms * 8192).neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RMS,
                    point: z_ms,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: act_r.scale_bb(div_ms).neg(),
        });

        let z_dr = z_tr.squeeze_ext10_vec(b"rmsdr_z", mr, true);
        online_claims[3].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_POW2,
                    point: z_dr.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_RRHO,
                    point: z_dr.clone(),
                    weight: Ext10::ONE.neg(),
                },
                LinearTermExt10::PointEval {
                    subtable: b + RGRP_DIFF_RHO,
                    point: z_dr,
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ONE,
        });
    }
    {
        let z13 = z_tr.squeeze_ext10_vec(b"spin_z", 13, true);
        let spin_ev = pull_init_eval(0, M0_SP_IN, z13.clone(), &mut init_cur, &mut online_claims)?;
        let a_ev = pull_init_eval(0, M0_A_PROJ, z13.clone(), &mut init_cur, &mut online_claims)?;
        let dt_ev = next_init_raw(&mut init_cur)?;
        let dt_pt = concat_pts(&[&z13[..4], &z13[8..13]]);
        weight_claims.push(PublicWeightClaim24L::point_eval(WST_GDN_DT, dt_pt, dt_ev));
        if spin_ev != a_ev.add(dt_ev) {
            return Err("GDN SP_IN == A_PROJ + DT_BIAS failed".into());
        }

        let z_gd = z_tr.squeeze_ext10_vec(b"gmd_z", 13, true);
        let (zh, zj, zg) = (&z_gd[..4], &z_gd[4..8], &z_gd[8..13]);
        let eq_zj = build_eq_table_lsb_ext10(zj);
        let d_terms: Vec<LinearTermExt10> = (0..16)
            .map(|j| {
                let jb = bits_to_ext10(j, 4);
                LinearTermExt10::PointEval {
                    subtable: M0_GAMMA,
                    point: concat_pts(&[zh, &jb, &jb, zg]),
                    weight: eq_zj[j],
                }
            })
            .collect();
        online_claims[0].push(JointLinearClaimExt10 {
            terms: d_terms,
            rhs: eval_lt_const_mle(zg, NUM_GDN_LAYERS).scale_bb(512),
        });
    }
    {
        let z10 = z_tr.squeeze_ext10_vec(b"smrow_z", 10, true);
        let z14_half = concat_pts(&[&[half_ext; 4], &z10]);
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![LinearTermExt10::PointEval {
                subtable: M1_SEL_MAX,
                point: z14_half.clone(),
                weight: Ext10::from_bb(16),
            }],
            rhs: eval_lt_const_mle(&z10[7..10], NUM_GQA_LAYERS),
        });
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_E_SM,
                    point: z14_half,
                    weight: Ext10::from_bb(16),
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: Ext10::ZERO,
        });
        online_claims[1].push(JointLinearClaimExt10 {
            terms: vec![
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM,
                    point: z10.clone(),
                    weight: Ext10::ONE,
                },
                LinearTermExt10::PointEval {
                    subtable: M1_Z_SM_M1,
                    point: z10.clone(),
                    weight: Ext10::ONE.neg(),
                },
            ],
            rhs: eval_lt_const_mle(&z10[7..10], NUM_GQA_LAYERS),
        });
    }

    if init_cur != init_slice.len() || term_cur != term_slice.len() {
        return Err("unused linear_point_evals entries in receipt".into());
    }

    tr.add_oracle_calls(z_tr.oracle_calls() - base_z_oracle);
    absorb_terminal_einsum_batch(
        &mut tr,
        term_slice,
        &receipt.weight_matmul_proofs,
        &receipt.sec_sec_proofs,
    );

    // Step G: Verify `WeightModelRoot24L` WHIR opening + 4-Matrix Joint Online ZK WHIR Batch.
    let pub_merkle_h = verify_public_weight_whir_24l(
        &receipt.model_root.weight_whir_root,
        &pub_w_shape,
        &weight_claims,
        &receipt.weight_whir_proof,
        &mut tr,
    )?;
    let onl_merkle_h = verify_online_whir_batch_24l(
        &receipt.online_tree_nonce,
        &receipt.online_joint_root,
        &shapes,
        [
            &online_claims[0],
            &online_claims[1],
            &online_claims[2],
            &online_claims[3],
        ],
        &receipt.online_whir_proof,
        &mut tr,
    )?;

    // The ledger of `soundness` is evaluated at these dimensions, and at no others.
    let online: usize = online_claims.iter().map(Vec::len).sum();
    let dims = (tr.interactive_rounds(), weight_claims.len(), online);
    if dims
        != (
            FULL_24L_EXPECTED_INTERACTIVE_ROUNDS,
            WEIGHT_CLAIMS,
            ONLINE_CLAIMS,
        )
    {
        return Err(format!("dimensions {dims:?} are not the ledger's"));
    }
    let q_verifier = tr.oracle_calls() + pub_merkle_h + onl_merkle_h;
    if q_verifier + dims.0 > 32_768 {
        return Err(format!(
            "verifier random-oracle query budget q_V + k = {} > 32768",
            q_verifier + dims.0
        ));
    }
    Ok(())
}
