//! Zero-intermediate-column GKR coprocessor (`AdditiveFftCo`) proving that a planar limb-major
//! `final_codeword` (`2^{final_vars + log_inv_rate}` `BinExt` elements) equals the Lin–Chung–Han
//! Additive FFT of `final_coeffs` (`2^{final_vars}` `BinExt` slots) on `U^(total_folds)`.

use crate::weight_sink::WeightSink;
use crate::structured::quad_next_claim;
use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::pcs::Subspaces;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_slab::binext_mul::{SLOT_BIT_VARS, SLOT_WORD_STRIDE, tilde_beta_frob};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::hidden::{Algebra, Plain, Tx};
use dsig_slab::{Bits, Claim, CoProver, CoVerifier, Layout, SegId};

pub const LABEL_FFT_BIND: &[u8] = b"dsig-recursion/fft-gkr/v1";
pub const LABEL_FFT_CW_VAL: &[u8] = b"dsig-recursion/fft-gkr/cw-val";
pub const LABEL_FFT_CW_BITS: &[u8] = b"dsig-recursion/fft-gkr/cw-bits";
pub const LABEL_FFT_CW_BIT_VAL: &[u8] = b"dsig-recursion/fft-gkr/cw-bit-val";
pub const LABEL_FFT_LAYER: &[u8] = b"dsig-recursion/fft-gkr/layer";
pub const LABEL_FFT_LAYER_FIN: &[u8] = b"dsig-recursion/fft-gkr/layer-fin";
pub const LABEL_FFT_COEFF_BITS: &[u8] = b"dsig-recursion/fft-gkr/coeff-bits";
pub const LABEL_FFT_COEFF_BIT_VAL: &[u8] = b"dsig-recursion/fft-gkr/coeff-bit-val";

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum AdditiveFftError {
    Segment,
    ProofShape,
    CwBitFinal,
    LayerFinal { layer: usize },
    CoeffBitFinal,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FftLayerProof {
    /// `d_final - s - 1` degree-3 sumcheck rounds (`[p(0), p(x2), p(x3)]`).
    pub rounds: Vec<Vec<BinExt>>,
    /// `[F0~(rho_j), F1~(rho_j)]`.
    pub finals: [BinExt; 2],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AdditiveFftProof {
    /// `CW~(r_0)`.
    pub cw_val: BinExt,
    /// `9` degree-2 rounds reducing `CW~(r_0)` to one bit-table claim on `cw_seg`.
    pub cw_bit_rounds: Vec<[BinExt; 2]>,
    pub cw_bit_val: BinExt,
    /// `final_vars` GKR layers from `s = 0` (`CW`) back to `s = final_vars` (`final_coeffs`).
    pub layers: Vec<FftLayerProof>,
    /// `9` degree-2 rounds reducing `final_coeffs~(r_coeffs)` to one bit-table claim on `coeffs_seg`.
    pub coeff_bit_rounds: Vec<[BinExt; 2]>,
    pub coeff_bit_val: BinExt,
}

impl AdditiveFftProof {
    pub fn byte_len(&self) -> usize {
        let layer_elems: usize = self.layers.iter().map(|l| l.rounds.iter().map(Vec::len).sum::<usize>() + 2).sum();
        BIN_EXT_BYTES * (1 + 2 * self.cw_bit_rounds.len() + 1 + layer_elems + 2 * self.coeff_bit_rounds.len() + 1)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.cw_val);
        w.count(self.cw_bit_rounds.len());
        for pair in &self.cw_bit_rounds {
            w.exts(pair);
        }
        w.ext(self.cw_bit_val);
        w.count(self.layers.len());
        for l in &self.layers {
            w.rounds(&l.rounds);
            w.exts(&l.finals);
        }
        w.count(self.coeff_bit_rounds.len());
        for pair in &self.coeff_bit_rounds {
            w.exts(pair);
        }
        w.ext(self.coeff_bit_val);
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let cw_val = r.ext()?;
        let n_cw = r.count()?;
        let cw_elems = r.exts(n_cw.checked_mul(2)?)?;
        let cw_bit_rounds = cw_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let cw_bit_val = r.ext()?;
        let n_layers = r.count()?;
        if n_layers > 32 {
            return None;
        }
        let mut layers = Vec::with_capacity(n_layers);
        for _ in 0..n_layers {
            let rounds = r.rounds()?;
            let finals: [BinExt; 2] = r.exts(2)?.try_into().ok()?;
            layers.push(FftLayerProof { rounds, finals });
        }
        let n_cb = r.count()?;
        let cb_elems = r.exts(n_cb.checked_mul(2)?)?;
        let coeff_bit_rounds = cb_elems.chunks_exact(2).map(|c| [c[0], c[1]]).collect();
        let coeff_bit_val = r.ext()?;
        r.finish()?;
        Some(Self { cw_val, cw_bit_rounds, cw_bit_val, layers, coeff_bit_rounds, coeff_bit_val })
    }
}

/// Coprocessor proving planar `CW` (in `cw_seg`) equals the LCH Additive FFT of `final_coeffs`
/// (in aligned sub-cube `coeffs_sub` of `coeffs_seg`).
///
/// Layout conventions:
/// - `cw_seg`: `vars == 6 + d_final + 3` (`d_final = final_vars + log_inv_rate`).
///   Word `(limb << d_final) | pos` (`limb in 0..5`, `pos in 0..2^d_final`) holds limb `limb` of `CW[pos]`.
///   Words with `limb in 5..8` are ignored by the rank-1 basis check (and may hold unrelated data such as canopies).
/// - `coeffs_seg`: holds an aligned sub-cube of `9 + final_vars` bits at sub-cube index `coeffs_sub`,
///   with each coefficient in standard `BinExtMulCo` 512-bit slot format (`words 0..5 = BinExt`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AdditiveFftCo {
    pub d0: usize,
    pub total_folds: usize,
    pub final_vars: usize,
    pub log_inv_rate: usize,
    pub cw_seg: SegId,
    pub coeffs_seg: SegId,
    pub coeffs_sub: usize,
}

#[inline(always)]
pub fn bit_reverse(x: usize, bits: usize) -> usize {
    if bits == 0 { 0 } else { x.reverse_bits() >> (usize::BITS as usize - bits) }
}

/// Evaluate `final_coeffs` (`2^final_vars`) on `U^(total_folds)` (`2^(final_vars + log_inv_rate)`),
/// returning all `final_vars + 1` intermediate layers `layers[0..=final_vars]` where `layers[0] = CW`
/// and `layers[final_vars]` is the bit-reversed repeated coefficient array.
pub fn eval_additive_fft_layers(
    final_coeffs: &[BinExt],
    d0: usize,
    total_folds: usize,
    final_vars: usize,
    log_inv_rate: usize,
) -> Vec<Vec<BinExt>> {
    assert_eq!(final_coeffs.len(), 1usize << final_vars);
    let d_final = final_vars + log_inv_rate;
    let subs = Subspaces::coset(d0, total_folds + final_vars);
    let rep = 1usize << log_inv_rate;
    let mut cur = vec![BinExt::ZERO; 1 << d_final];
    for blk in 0..(1usize << final_vars) {
        let c = final_coeffs[bit_reverse(blk, final_vars)];
        cur[blk * rep..(blk + 1) * rep].fill(c);
    }
    let mut layers = vec![Vec::new(); final_vars + 1];
    layers[final_vars] = cur.clone();
    for s_local in (0..final_vars).rev() {
        let step_global = total_folds + s_local;
        let half = 1usize << (d_final - s_local - 1);
        let block = half << 1;
        let mut next = vec![BinExt::ZERO; 1 << d_final];
        for b in 0..(1usize << s_local) {
            let base = b * block;
            for j in 0..half {
                let tw = subs.twiddle(step_global, j);
                let o = cur[base + half + j];
                let lo = cur[base + j] ^ o.mul_gf64(tw);
                next[base + 2 * j] = lo;
                next[base + 2 * j + 1] = lo ^ o;
            }
        }
        layers[s_local] = next.clone();
        cur = next;
    }
    layers
}

/// Write planar `CW` (`2^d_final` elements) into `cw_seg` words `(limb << d_final) | pos` (`limb in 0..5`).
pub fn write_planar_cw(cw_seg_words: &mut [u64], d_final: usize, cw: &[BinExt]) {
    let n = 1usize << d_final;
    assert_eq!(cw.len(), n);
    assert!(cw_seg_words.len() >= 5 * n);
    for (pos, v) in cw.iter().enumerate() {
        for limb in 0..5 {
            cw_seg_words[(limb << d_final) | pos] = v.0[limb].0;
        }
    }
}

/// Read planar `CW` (`2^d_final` elements) from `cw_seg` words `(limb << d_final) | pos`.
pub fn read_planar_cw(cw_seg_words: &[u64], d_final: usize) -> Vec<BinExt> {
    let n = 1usize << d_final;
    assert!(cw_seg_words.len() >= 5 * n);
    (0..n)
        .map(|pos| BinExt(core::array::from_fn(|limb| GF2_64(cw_seg_words[(limb << d_final) | pos]))))
        .collect()
}

/// Canonical 512-entry `beta(idx)` table: `Y^(idx/64) * X^(idx%64)` for `idx < 320`, `0` for `320..512`.
fn beta_512_table() -> Vec<BinExt> {
    let mut w = vec![BinExt::ZERO; 1 << SLOT_BIT_VARS];
    for limb in 0..5 {
        for j in 0..64 {
            let mut arr = [GF2_64::ZERO; 5];
            arr[limb] = GF2_64(1u64 << j);
            w[(limb << 6) | j] = BinExt(arr);
        }
    }
    w
}

fn prove_quad_9(mut w: Vec<BinExt>, mut m: Vec<BinExt>, label: &[u8], t: &mut BinTranscript) -> (Vec<[BinExt; 2]>, Vec<BinExt>, BinExt) {
    assert_eq!(w.len(), 1 << SLOT_BIT_VARS);
    assert_eq!(m.len(), 1 << SLOT_BIT_VARS);
    let mut rounds = Vec::with_capacity(SLOT_BIT_VARS);
    let mut point = Vec::with_capacity(SLOT_BIT_VARS);
    for _ in 0..SLOT_BIT_VARS {
        let msg = pair_products_c02(&w, &m);
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        rounds.push(msg);
        point.push(r);
        w = fold(&w, r);
        m = fold(&m, r);
    }
    (rounds, point, m[0])
}

fn verify_quad_9(
    mut claim: BinExt,
    rounds: &[[BinExt; 2]],
    label: &[u8],
    t: &mut BinTranscript,
) -> Option<(Vec<BinExt>, BinExt)> {
    if rounds.len() != SLOT_BIT_VARS {
        return None;
    }
    let mut point = Vec::with_capacity(SLOT_BIT_VARS);
    for &msg in rounds {
        t.absorb_ext(label, &msg);
        let r = t.challenge_ext();
        claim = quad_next_claim(claim, msg, r);
        point.push(r);
    }
    Some((point, claim))
}

impl AdditiveFftCo {
    pub fn d_final(&self) -> usize {
        self.final_vars + self.log_inv_rate
    }

    pub fn cw_seg_vars(&self) -> usize {
        6 + self.d_final() + 3
    }

    fn check_layout(&self, layout: &Layout) -> Result<(), AdditiveFftError> {
        let d_final = self.d_final();
        let coeff_vars = SLOT_BIT_VARS + self.final_vars;
        let ok = self.final_vars >= 1
            && self.final_vars <= 12
            && self.log_inv_rate >= 1
            && self.d0 == self.total_folds + d_final
            && layout.segments().get(self.cw_seg.0).is_some_and(|s| s.vars == self.cw_seg_vars())
            && layout.segments().get(self.coeffs_seg.0).is_some_and(|s| {
                s.vars >= coeff_vars && self.coeffs_sub < (1usize << (s.vars - coeff_vars))
            });
        if ok { Ok(()) } else { Err(AdditiveFftError::Segment) }
    }

    fn bind(&self, layout: &Layout, t: &mut BinTranscript) -> Result<Vec<BinExt>, AdditiveFftError> {
        self.check_layout(layout)?;
        let params = [
            self.d0,
            self.total_folds,
            self.final_vars,
            self.log_inv_rate,
            self.cw_seg.0,
            self.coeffs_seg.0,
            self.coeffs_sub,
        ]
        .map(|x| x as u64);
        t.absorb_words(LABEL_FFT_BIND, &params);
        Ok(t.challenge_exts(self.d_final()))
    }
}

impl CoProver for AdditiveFftCo {
    type Proof = AdditiveFftProof;
    type Error = AdditiveFftError;

    fn prove(
        &self,
        table: &Bits<'_>,
        _rng: &mut XofRng,
        t: &mut BinTranscript,
    ) -> Result<(AdditiveFftProof, Vec<Claim>), AdditiveFftError> {
        let r0 = self.bind(table.layout, t)?;
        let d_final = self.d_final();
        let n_cw = 1usize << d_final;
        let n_coeffs = 1usize << self.final_vars;

        // Read `final_coeffs` from aligned sub-cube `coeffs_sub` of `coeffs_seg`.
        let coeff_words_per_sub = n_coeffs * SLOT_WORD_STRIDE;
        let coeff_seg = table.segment(self.coeffs_seg);
        let coeff_base = self.coeffs_sub * coeff_words_per_sub;
        let coeff_slice = &coeff_seg[coeff_base..coeff_base + coeff_words_per_sub];
        let final_coeffs: Vec<BinExt> = (0..n_coeffs)
            .map(|c| {
                let off = c * SLOT_WORD_STRIDE;
                BinExt(core::array::from_fn(|k| GF2_64(coeff_slice[off + k])))
            })
            .collect();

        // Compute all `final_vars + 1` FFT layers; layer 0 must equal committed planar `CW`.
        let fft_layers = eval_additive_fft_layers(&final_coeffs, self.d0, self.total_folds, self.final_vars, self.log_inv_rate);
        let cw_seg = table.segment(self.cw_seg);
        let eq_r0 = eq_table(&r0);

        // Fold `cw_seg` across `pos = r0` into 512 bit slots `(limb << 6) | j` (zero field muls!).
        let mut m_cw = vec![BinExt::ZERO; 1 << SLOT_BIT_VARS];
        for limb in 0..8usize {
            let limb_words = &cw_seg[limb * n_cw..(limb + 1) * n_cw];
            for (pos, &word) in limb_words.iter().enumerate() {
                let mut rem = word;
                let er = eq_r0[pos];
                if rem == 0 || er == BinExt::ZERO {
                    continue;
                }
                let base = limb << 6;
                while rem != 0 {
                    let j = rem.trailing_zeros() as usize;
                    m_cw[base | j] ^= er;
                    rem &= rem - 1;
                }
            }
        }
        let beta = beta_512_table();
        let cw_val = (0..320).fold(BinExt::ZERO, |acc, idx| acc ^ (beta[idx] * m_cw[idx]));
        t.absorb_ext(LABEL_FFT_CW_VAL, &[cw_val]);

        let (cw_bit_rounds, rho_cw_jk, cw_bit_val) = prove_quad_9(beta.clone(), m_cw, LABEL_FFT_CW_BITS, t);
        t.absorb_ext(LABEL_FFT_CW_BIT_VAL, &[cw_bit_val]);

        // GKR layers `s = 0 .. final_vars`: reduce `T_s~(r_s)` to `T_{s+1}~(r_{s+1})`.
        let subs = Subspaces::coset(self.d0, self.total_folds + self.final_vars);
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);

        let mut r_cur = r0.clone();
        let mut layers = Vec::with_capacity(self.final_vars);
        for s in 0..self.final_vars {
            let half_bits = d_final - s - 1;
            let half = 1usize << half_bits;
            let step_global = self.total_folds + s;
            let r_u = r_cur[0];
            let r_j = &r_cur[1..1 + half_bits];
            let r_b = &r_cur[1 + half_bits..d_final];

            // Fold `fft_layers[s + 1]` over top `s` bits `r_b` into `(F0, F1)` of length `half`.
            let eq_b = eq_table(r_b);
            let mut f0 = vec![BinExt::ZERO; half];
            let mut f1 = vec![BinExt::ZERO; half];
            let block = half << 1;
            for (b, &eb) in eq_b.iter().enumerate() {
                if eb == BinExt::ZERO {
                    continue;
                }
                let base = b * block;
                for j in 0..half {
                    f0[j] ^= eb * fft_layers[s + 1][base + j];
                    f1[j] ^= eb * fft_layers[s + 1][base + half + j];
                }
            }

            let mut e_tbl = eq_table(r_j);
            let mut tw_tbl: Vec<BinExt> = (0..half).map(|j| r_u ^ BinExt::from_gf64(subs.twiddle(step_global, j))).collect();
            let mut rounds = Vec::with_capacity(half_bits);
            let mut rho_j = Vec::with_capacity(half_bits);
            for _ in 0..half_bits {
                let pairs = e_tbl.len() / 2;
                let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                for k in 0..pairs {
                    let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                    let (a0, a1) = (f0[2 * k], f0[2 * k + 1]);
                    let (b0, b1) = (f1[2 * k], f1[2 * k + 1]);
                    let (t0, t1) = (tw_tbl[2 * k], tw_tbl[2 * k + 1]);
                    s0 ^= e0 * (a0 ^ (t0 * b0));
                    s1 ^= e1 * (a1 ^ (t1 * b1));
                    let (de, da, db, dt) = (e0 ^ e1, a0 ^ a1, b0 ^ b1, t0 ^ t1);
                    s2 ^= (e0 ^ (x2 * de)) * ((a0 ^ (x2 * da)) ^ ((t0 ^ (x2 * dt)) * (b0 ^ (x2 * db))));
                    s3 ^= (e0 ^ (x3 * de)) * ((a0 ^ (x3 * da)) ^ ((t0 ^ (x3 * dt)) * (b0 ^ (x3 * db))));
                }
                let msg = encode_round_evals(&[s0, s1, s2, s3]);
                t.absorb_ext(LABEL_FFT_LAYER, &msg);
                let r = t.challenge_ext();
                rounds.push(msg);
                rho_j.push(r);
                e_tbl = fold(&e_tbl, r);
                f0 = fold(&f0, r);
                f1 = fold(&f1, r);
                tw_tbl = fold(&tw_tbl, r);
            }
            let finals = [f0[0], f1[0]];
            t.absorb_ext(LABEL_FFT_LAYER_FIN, &finals);
            let beta_s = t.challenge_ext();
            layers.push(FftLayerProof { rounds, finals });

            let mut next_r = Vec::with_capacity(d_final);
            next_r.extend_from_slice(&rho_j);
            next_r.push(beta_s);
            next_r.extend_from_slice(r_b);
            r_cur = next_r;
        }

        // Terminal bit-table check on `final_coeffs` at `r_coeffs[k] = r_cur[d_final - 1 - k]`.
        let r_coeffs: Vec<BinExt> = (0..self.final_vars).map(|k| r_cur[d_final - 1 - k]).collect();
        let eq_rc = eq_table(&r_coeffs);
        let mut m_c = vec![BinExt::ZERO; 1 << SLOT_BIT_VARS];
        for (c, &ec) in eq_rc.iter().enumerate() {
            if ec == BinExt::ZERO {
                continue;
            }
            let base = c * SLOT_WORD_STRIDE;
            for limb in 0..SLOT_WORD_STRIDE {
                let mut rem = coeff_slice[base + limb];
                let lb = limb << 6;
                while rem != 0 {
                    let j = rem.trailing_zeros() as usize;
                    m_c[lb | j] ^= ec;
                    rem &= rem - 1;
                }
            }
        }
        let (coeff_bit_rounds, rho_c_jk, coeff_bit_val) = prove_quad_9(beta, m_c, LABEL_FFT_COEFF_BITS, t);
        t.absorb_ext(LABEL_FFT_COEFF_BIT_VAL, &[coeff_bit_val]);

        let mut cw_pt = Vec::with_capacity(self.cw_seg_vars());
        cw_pt.extend_from_slice(&rho_cw_jk[..6]);
        cw_pt.extend_from_slice(&r0);
        cw_pt.extend_from_slice(&rho_cw_jk[6..9]);

        let mut coeff_pt = Vec::with_capacity(SLOT_BIT_VARS + self.final_vars);
        coeff_pt.extend_from_slice(&rho_c_jk);
        coeff_pt.extend_from_slice(&r_coeffs);

        let claims = vec![
            (table.layout.lift(self.cw_seg, &cw_pt), cw_bit_val),
            (table.layout.lift_sub(self.coeffs_seg, &coeff_pt, self.coeffs_sub), coeff_bit_val),
        ];
        Ok((
            AdditiveFftProof {
                cw_val,
                cw_bit_rounds,
                cw_bit_val,
                layers,
                coeff_bit_rounds,
                coeff_bit_val,
            },
            claims,
        ))
    }
}

impl CoVerifier for AdditiveFftCo {
    type Proof = AdditiveFftProof;
    type Error = AdditiveFftError;

    fn verify(
        &self,
        layout: &Layout,
        proof: &AdditiveFftProof,
        t: &mut BinTranscript,
    ) -> Result<Vec<Claim>, AdditiveFftError> {
        let r0 = self.bind(layout, t)?;
        let d_final = self.d_final();
        if proof.layers.len() != self.final_vars {
            return Err(AdditiveFftError::ProofShape);
        }
        t.absorb_ext(LABEL_FFT_CW_VAL, &[proof.cw_val]);
        let (rho_cw_jk, f_cw_bits) =
            verify_quad_9(proof.cw_val, &proof.cw_bit_rounds, LABEL_FFT_CW_BITS, t).ok_or(AdditiveFftError::ProofShape)?;
        t.absorb_ext(LABEL_FFT_CW_BIT_VAL, &[proof.cw_bit_val]);
        if f_cw_bits != tilde_beta_frob(0, &rho_cw_jk) * proof.cw_bit_val {
            return Err(AdditiveFftError::CwBitFinal);
        }

        let subs = Subspaces::coset(self.d0, self.total_folds + self.final_vars);
        let mut r_cur = r0.clone();
        let mut v_cur = proof.cw_val;
        for (s, lp) in proof.layers.iter().enumerate() {
            let half_bits = d_final - s - 1;
            let step_global = self.total_folds + s;
            let r_u = r_cur[0];
            let r_j = &r_cur[1..1 + half_bits];
            let r_b = &r_cur[1 + half_bits..d_final];

            let (rho_j, reduced) = verify_rounds(t, LABEL_FFT_LAYER, v_cur, &lp.rounds, half_bits, 3)
                .ok_or(AdditiveFftError::ProofShape)?;
            let basis = subs.step_basis(step_global);
            let tw_val = rho_j
                .iter()
                .enumerate()
                .fold(BinExt::from_gf64(subs.twiddle(step_global, 0)), |acc, (u, &rj)| acc ^ rj.mul_gf64(basis[u]));
            let [v0, v1] = lp.finals;
            if reduced != eq_eval(r_j, &rho_j) * (v0 ^ ((r_u ^ tw_val) * v1)) {
                return Err(AdditiveFftError::LayerFinal { layer: s });
            }
            t.absorb_ext(LABEL_FFT_LAYER_FIN, &lp.finals);
            let beta_s = t.challenge_ext();
            v_cur = v0 ^ (beta_s * (v0 ^ v1));

            let mut next_r = Vec::with_capacity(d_final);
            next_r.extend_from_slice(&rho_j);
            next_r.push(beta_s);
            next_r.extend_from_slice(r_b);
            r_cur = next_r;
        }

        let r_coeffs: Vec<BinExt> = (0..self.final_vars).map(|k| r_cur[d_final - 1 - k]).collect();
        let (rho_c_jk, f_coeff_bits) =
            verify_quad_9(v_cur, &proof.coeff_bit_rounds, LABEL_FFT_COEFF_BITS, t).ok_or(AdditiveFftError::ProofShape)?;
        t.absorb_ext(LABEL_FFT_COEFF_BIT_VAL, &[proof.coeff_bit_val]);
        if f_coeff_bits != tilde_beta_frob(0, &rho_c_jk) * proof.coeff_bit_val {
            return Err(AdditiveFftError::CoeffBitFinal);
        }

        let mut cw_pt = Vec::with_capacity(self.cw_seg_vars());
        cw_pt.extend_from_slice(&rho_cw_jk[..6]);
        cw_pt.extend_from_slice(&r0);
        cw_pt.extend_from_slice(&rho_cw_jk[6..9]);

        let mut coeff_pt = Vec::with_capacity(SLOT_BIT_VARS + self.final_vars);
        coeff_pt.extend_from_slice(&rho_c_jk);
        coeff_pt.extend_from_slice(&r_coeffs);

        Ok(vec![
            (layout.lift(self.cw_seg, &cw_pt), proof.cw_bit_val),
            (layout.lift_sub(self.coeffs_seg, &coeff_pt, self.coeffs_sub), proof.coeff_bit_val),
        ])
    }
}

// ------------------------------------------------------------------------------------------------
// Folded Radix-4 Additive FFT GKR (`Radix4FftGkrSpec`): 5 layers, 35 deg-4 monomial rounds,
// folded directly into `UnifiedStepCo`'s single whole-table inner sumcheck!
// ------------------------------------------------------------------------------------------------

pub const LABEL_R4FFT_CW_VAL: &[u8] = b"dsig-recursion/r4fft/cw-val";
pub const LABEL_R4FFT_LAYER: &[u8] = b"dsig-recursion/r4fft/layer";
pub const LABEL_R4FFT_FIN: &[u8] = b"dsig-recursion/r4fft/fin";

/// Interpolate a degree-4 polynomial `p(X) = c0 ^ c1*X ^ c2*X^2 ^ c3*X^3 ^ c4*X^4` over `BinExt`
/// from evaluations `[p(0), p(1), p(x2), p(x3), p(x4)]` (`x_k = GF2_64(k)`), returning `[c0, c2, c3, c4]`
/// where `c1 = (p(0) ^ p(1)) ^ c2 ^ c3 ^ c4`.
pub fn deg4_evals_to_monomial_c0234(evals: [BinExt; 5]) -> [BinExt; 4] {
    let xs: [GF2_64; 5] = [GF2_64(0), GF2_64(1), GF2_64(2), GF2_64(3), GF2_64(4)];
    // Newton divided differences `dd[k]` on `xs[0..5]`.
    let mut dd = evals;
    for k in 1..5usize {
        for i in (k..5).rev() {
            let denom = xs[i] ^ xs[i - k];
            assert!(denom != GF2_64::ZERO, "distinct interpolation nodes");
            let inv = denom.inverse();
            dd[i] = (dd[i] ^ dd[i - 1]).mul_gf64(inv);
        }
    }
    // Convert Newton form `sum_{k=0..4} dd[k] * prod_{j<k} (X ^ xs[j])` into monomial coeffs `c[0..5]`.
    let mut c = [BinExt::ZERO; 5];
    let mut basis = [GF2_64::ZERO; 5];
    basis[0] = GF2_64::ONE;
    for k in 0..5usize {
        for d in 0..=k {
            c[d] ^= dd[k].mul_gf64(basis[d]);
        }
        if k + 1 < 5 {
            let xk = xs[k];
            let mut next = [GF2_64::ZERO; 5];
            for d in 0..=k {
                next[d + 1] ^= basis[d];
                next[d] ^= basis[d] * xk;
            }
            basis = next;
        }
    }
    debug_assert_eq!(c[1], (evals[0] ^ evals[1]) ^ c[2] ^ c[3] ^ c[4]);
    [c[0], c[2], c[3], c[4]]
}

/// Evaluate one degree-4 monomial Horner round: `c1 = claim ^ c2 ^ c3 ^ c4`, `p(r) = (((c4*r ^ c3)*r ^ c2)*r ^ c1)*r ^ c0`.
#[inline]
pub fn deg4_monomial_next_claim(claim: BinExt, [c0, c2, c3, c4]: [BinExt; 4], r: BinExt) -> BinExt {
    let c1 = claim ^ c2 ^ c3 ^ c4;
    let t1 = (c4 * r) ^ c3;
    let t2 = (t1 * r) ^ c2;
    let t3 = (t2 * r) ^ c1;
    (t3 * r) ^ c0
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Radix4FftLayerProof {
    /// `d_final - 2*layer - 2` degree-4 monomial rounds `[c0, c2, c3, c4]`.
    pub rounds: Vec<[BinExt; 4]>,
    /// `[F00~(rho_j), F01~(rho_j), F10~(rho_j), F11~(rho_j)]`.
    pub finals: [BinExt; 4],
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Radix4FftGkrProof {
    pub cw_val: BinExt,
    /// `final_vars / 2` radix-4 GKR layers.
    pub layers: Vec<Radix4FftLayerProof>,
}

impl Radix4FftGkrProof {
    pub fn byte_len(&self) -> usize {
        let le: usize = self.layers.iter().map(|l| 4 * l.rounds.len() + 4).sum();
        BIN_EXT_BYTES * (1 + le)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.cw_val);
        w.count(self.layers.len());
        for l in &self.layers {
            w.count(l.rounds.len());
            for r in &l.rounds {
                w.exts(r);
            }
            w.exts(&l.finals);
        }
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let cw_val = r.ext()?;
        let nl = r.count()?;
        if nl > 16 {
            return None;
        }
        let mut layers = Vec::with_capacity(nl);
        for _ in 0..nl {
            let nr = r.count()?;
            let elems = r.exts(nr.checked_mul(4)?)?;
            let rounds = elems.chunks_exact(4).map(|c| [c[0], c[1], c[2], c[3]]).collect();
            let finals: [BinExt; 4] = r.exts(4)?.try_into().ok()?;
            layers.push(Radix4FftLayerProof { rounds, finals });
        }
        r.finish()?;
        Some(Self { cw_val, layers })
    }
}

/// Verified challenges and scalar claims folded directly into `UnifiedStepCo`'s single inner sumcheck.
/// The two claims are values of the verifier's mode ([`dsig_slab::hidden::Algebra::V`]): field
/// elements in the transparent mode, hidden values in the hiding mode.
#[derive(Clone, Debug)]
pub struct Radix4FftGkrObligation<V = BinExt> {
    pub r0: Vec<BinExt>,
    /// The block coordinate, empty for a single codeword.
    pub r_batch: Vec<BinExt>,
    pub r_coeffs: Vec<BinExt>,
    pub cw_val: V,
    pub coeffs_val: V,
}

/// Physical order of the two word axes. Tuple order shares the
/// codeword directly with a five-limb, single-address SelfShout arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CodewordOrder {
    Planar,
    Tuple,
}

/// Folded radix-4 (`2` FFT steps per GKR layer, `final_vars` even) Additive FFT specification.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Radix4FftGkrSpec {
    pub order: CodewordOrder,
    pub d0: usize,
    pub total_folds: usize,
    pub final_vars: usize,
    pub log_inv_rate: usize,
    pub cw_seg: SegId,
    pub coeffs_seg: SegId,
    pub coeffs_sub: usize,
    /// `2^batch_vars` independent codewords under one argument. Block `b`
    /// of `cw_seg`, addressed by the bits above the position and limb
    /// axes, is the transform of coefficient block `coeffs_sub + b`. The
    /// claims are taken at one drawn block coordinate.
    pub batch_vars: usize,
}

impl Radix4FftGkrSpec {
    /// (position, limb) bit ranges for the analytical reader and verifier VM.
    pub(crate) fn axes(&self) -> (core::ops::Range<usize>, core::ops::Range<usize>) {
        let d = self.d_final();
        match self.order {
            CodewordOrder::Planar => (6..6 + d, 6 + d..9 + d),
            CodewordOrder::Tuple => (9..9 + d, 6..9),
        }
    }

    fn strides(&self) -> (usize, usize) {
        let (position, limb) = self.axes();
        (1 << (position.start - 6), 1 << (limb.start - 6))
    }

    #[inline]
    pub fn d_final(&self) -> usize {
        self.final_vars + self.log_inv_rate
    }

    #[inline]
    pub fn num_layers(&self) -> usize {
        self.final_vars / 2
    }

    #[inline]
    pub fn cw_seg_vars(&self) -> usize {
        6 + self.d_final() + 3 + self.batch_vars
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        let d_final = self.d_final();
        let coeff_vars = SLOT_BIT_VARS + self.final_vars;
        self.final_vars >= 2
            && self.final_vars.is_multiple_of(2)
            && self.final_vars <= 12
            && self.log_inv_rate >= 1
            && self.d0 == self.total_folds + d_final
            && layout.segments().get(self.cw_seg.0).is_some_and(|s| s.vars == self.cw_seg_vars())
            && layout
                .segments()
                .get(self.coeffs_seg.0)
                .is_some_and(|s| {
                    s.vars >= coeff_vars + self.batch_vars
                        && self.coeffs_sub.is_multiple_of(1usize << self.batch_vars)
                        && self.coeffs_sub < (1usize << (s.vars - coeff_vars))
                })
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(match self.order {
            CodewordOrder::Planar => b"dsig-recursion/r4fft-spec/v1",
            CodewordOrder::Tuple => b"dsig-recursion/r4fft-tuple/v1",
        });
        for x in [
            self.d0,
            self.total_folds,
            self.final_vars,
            self.log_inv_rate,
            self.cw_seg.0,
            self.coeffs_seg.0,
            self.coeffs_sub,
        ] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
        // A single codeword keeps the digest it had before blocks existed.
        if self.batch_vars != 0 {
            out.extend_from_slice(b"batch");
            out.extend_from_slice(&(self.batch_vars as u64).to_le_bytes());
        }
    }

    fn draw_batch(&self, t: &mut BinTranscript) -> Vec<BinExt> {
        if self.batch_vars == 0 { Vec::new() } else { t.challenge_exts(self.batch_vars) }
    }

    /// The field elements the prover sends: `cw_val`, then per layer its rounds and four finals.
    pub fn sends(&self) -> usize {
        1 + (0..self.num_layers()).map(|l| 4 * (self.d_final() - 2 * l - 2) + 4).sum::<usize>()
    }

    /// The transparent prover: [`Self::prove_in`] on the transparent channel.
    pub fn prove(
        &self,
        layout: &Layout,
        words: &[u64],
        t: &mut BinTranscript,
    ) -> (Radix4FftGkrProof, Radix4FftGkrObligation) {
        self.prove_in(layout, words, &mut Tx::plain(t))
    }

    /// Prove in the mode of `tx`. The proof carries the values as sent; the obligation carries
    /// their true values.
    pub fn prove_in(
        &self,
        layout: &Layout,
        words: &[u64],
        tx: &mut Tx<'_>,
    ) -> (Radix4FftGkrProof, Radix4FftGkrObligation) {
        let d_final = self.d_final();
        let n_cw = 1usize << d_final;
        let n_coeffs = 1usize << self.final_vars;

        let r0 = tx.draw_challenges(d_final);
        let r_batch = if self.batch_vars == 0 { Vec::new() } else { tx.draw_challenges(self.batch_vars) };
        let eq_batch = eq_table(&r_batch);

        // The transform is linear and the same in every block, so the
        // layers run once, on the blocks' coefficients combined at
        // `r_batch`. Compute all `final_vars + 1` FFT layers of that.
        let coeff_words_per_sub = n_coeffs * SLOT_WORD_STRIDE;
        let coeff_seg = &words[layout.word_range(self.coeffs_seg)];
        let mut final_coeffs = vec![BinExt::ZERO; n_coeffs];
        for (b, &eb) in eq_batch.iter().enumerate() {
            let coeff_base = (self.coeffs_sub + b) * coeff_words_per_sub;
            let coeff_slice = &coeff_seg[coeff_base..coeff_base + coeff_words_per_sub];
            for (c, out) in final_coeffs.iter_mut().enumerate() {
                let off = c * SLOT_WORD_STRIDE;
                *out ^= eb * BinExt(core::array::from_fn(|k| GF2_64(coeff_slice[off + k])));
            }
        }
        let fft_layers = eval_additive_fft_layers(&final_coeffs, self.d0, self.total_folds, self.final_vars, self.log_inv_rate);

        // Evaluate the committed `CW` blocks at `(r0, r_batch)`.
        let cw_seg = &words[layout.word_range(self.cw_seg)];
        let eq_r0 = eq_table(&r0);
        let (pos_stride, limb_stride) = self.strides();
        let block_words = 1usize << (d_final + 3);
        let cw_val = eq_batch.iter().enumerate().fold(BinExt::ZERO, |acc, (b, &eb)| {
            let block = &cw_seg[b * block_words..(b + 1) * block_words];
            let at_r0 = (0..n_cw).fold(BinExt::ZERO, |acc, pos| {
                let v = BinExt(core::array::from_fn(|limb| GF2_64(block[limb * limb_stride + pos * pos_stride])));
                acc ^ (eq_r0[pos] * v)
            });
            acc ^ (eb * at_r0)
        });
        let cw_sent = tx.send(LABEL_R4FFT_CW_VAL, &[cw_val])[0];

        let subs = Subspaces::coset(self.d0, self.total_folds + self.final_vars);
        let eval_nodes = [BinExt::domain_node(2), BinExt::domain_node(3), BinExt::domain_node(4)];

        let mut r_cur = r0.clone();
        let mut v_cur = cw_val;
        let mut layers = Vec::with_capacity(self.num_layers());

        for l in 0..self.num_layers() {
            let s0 = 2 * l;
            let q_bits = d_final - s0 - 2;
            let quarter = 1usize << q_bits;
            let step0 = self.total_folds + s0;
            let step1 = step0 + 1;

            let r_u0 = r_cur[0];
            let r_u1 = r_cur[1];
            let r_j = &r_cur[2..2 + q_bits];
            let r_b = &r_cur[2 + q_bits..d_final];

            // Fold `fft_layers[s0 + 2]` across top `s0` bits `r_b` into 4 quarters `f[0..4]` of len `quarter`.
            let eq_b = eq_table(r_b);
            let mut f = [
                vec![BinExt::ZERO; quarter],
                vec![BinExt::ZERO; quarter],
                vec![BinExt::ZERO; quarter],
                vec![BinExt::ZERO; quarter],
            ];
            let block = quarter << 2;
            for (b, &eb) in eq_b.iter().enumerate() {
                if eb == BinExt::ZERO {
                    continue;
                }
                let base = b * block;
                for j in 0..quarter {
                    f[0][j] ^= eb * fft_layers[s0 + 2][base + j];
                    f[1][j] ^= eb * fft_layers[s0 + 2][base + quarter + j];
                    f[2][j] ^= eb * fft_layers[s0 + 2][base + 2 * quarter + j];
                    f[3][j] ^= eb * fft_layers[s0 + 2][base + 3 * quarter + j];
                }
            }

            let k_gf64 = subs.step_basis(step0)[0];
            let u1_k = r_u1.mul_gf64(k_gf64);
            let mut e_tbl = eq_table(r_j);
            let mut a_tbl: Vec<BinExt> = (0..quarter)
                .map(|j| r_u0 ^ BinExt::from_gf64(subs.twiddle(step0, j << 1)))
                .collect();
            let mut b_tbl: Vec<BinExt> = (0..quarter)
                .map(|j| BinExt::from_gf64(subs.twiddle(step1, j)))
                .collect();

            let mut rounds = Vec::with_capacity(q_bits);
            let mut rho_j = Vec::with_capacity(q_bits);
            for _ in 0..q_bits {
                let half = e_tbl.len() / 2;
                let mut evals = [BinExt::ZERO; 5];
                let eval_term = |e: BinExt, a: BinExt, b: BinExt, f00: BinExt, f01: BinExt, f10: BinExt, f11: BinExt| -> BinExt {
                    let b_u1 = b ^ r_u1;
                    let a_u1k = a ^ u1_k;
                    let c11 = (a * b_u1) ^ (u1_k * (b ^ BinExt::ONE));
                    e * (f00 ^ (b_u1 * f01) ^ (a_u1k * f10) ^ (c11 * f11))
                };
                for idx in 0..half {
                    let (e0, e1) = (e_tbl[2 * idx], e_tbl[2 * idx + 1]);
                    let (a0, a1) = (a_tbl[2 * idx], a_tbl[2 * idx + 1]);
                    let (b0, b1) = (b_tbl[2 * idx], b_tbl[2 * idx + 1]);
                    let (f00_0, f00_1) = (f[0][2 * idx], f[0][2 * idx + 1]);
                    let (f01_0, f01_1) = (f[1][2 * idx], f[1][2 * idx + 1]);
                    let (f10_0, f10_1) = (f[2][2 * idx], f[2][2 * idx + 1]);
                    let (f11_0, f11_1) = (f[3][2 * idx], f[3][2 * idx + 1]);
                    evals[0] ^= eval_term(e0, a0, b0, f00_0, f01_0, f10_0, f11_0);
                    evals[1] ^= eval_term(e1, a1, b1, f00_1, f01_1, f10_1, f11_1);
                    let (de, da, db) = (e0 ^ e1, a0 ^ a1, b0 ^ b1);
                    let (df00, df01, df10, df11) = (f00_0 ^ f00_1, f01_0 ^ f01_1, f10_0 ^ f10_1, f11_0 ^ f11_1);
                    for (ni, &xn) in eval_nodes.iter().enumerate() {
                        evals[2 + ni] ^= eval_term(
                            e0 ^ (xn * de),
                            a0 ^ (xn * da),
                            b0 ^ (xn * db),
                            f00_0 ^ (xn * df00),
                            f01_0 ^ (xn * df01),
                            f10_0 ^ (xn * df10),
                            f11_0 ^ (xn * df11),
                        );
                    }
                }
                let msg = deg4_evals_to_monomial_c0234(evals);
                let sent = tx.send(LABEL_R4FFT_LAYER, &msg);
                let r = tx.draw_challenge();
                v_cur = deg4_monomial_next_claim(v_cur, msg, r);
                rounds.push([sent[0], sent[1], sent[2], sent[3]]);
                rho_j.push(r);
                e_tbl = fold(&e_tbl, r);
                a_tbl = fold(&a_tbl, r);
                b_tbl = fold(&b_tbl, r);
                for q in &mut f {
                    *q = fold(q, r);
                }
            }
            let finals = [f[0][0], f[1][0], f[2][0], f[3][0]];
            let sent = tx.send(LABEL_R4FFT_FIN, &finals);
            let beta0 = tx.draw_challenge();
            let beta1 = tx.draw_challenge();
            let lo = finals[0] ^ (beta0 * (finals[0] ^ finals[1]));
            let hi = finals[2] ^ (beta0 * (finals[2] ^ finals[3]));
            v_cur = lo ^ (beta1 * (lo ^ hi));

            let mut next_r = Vec::with_capacity(d_final);
            next_r.extend_from_slice(&rho_j);
            next_r.push(beta0);
            next_r.push(beta1);
            next_r.extend_from_slice(r_b);
            r_cur = next_r;
            layers.push(Radix4FftLayerProof { rounds, finals: [sent[0], sent[1], sent[2], sent[3]] });
        }

        let r_coeffs: Vec<BinExt> = (0..self.final_vars).map(|k| r_cur[d_final - 1 - k]).collect();
        (
            Radix4FftGkrProof { cw_val: cw_sent, layers },
            Radix4FftGkrObligation { r0, r_batch, r_coeffs, cw_val, coeffs_val: v_cur },
        )
    }

    /// The transparent verifier: [`Self::verify_in`] in the transparent mode.
    pub fn verify(&self, proof: &Radix4FftGkrProof, t: &mut BinTranscript) -> Option<Radix4FftGkrObligation> {
        self.verify_in(&mut Plain, proof, t)
    }

    /// Verify in the mode of `a`. Every check is linear in the sent values, so the hiding mode
    /// takes no product of hidden values.
    pub fn verify_in<A: Algebra>(
        &self,
        a: &mut A,
        proof: &Radix4FftGkrProof,
        t: &mut BinTranscript,
    ) -> Option<Radix4FftGkrObligation<A::V>> {
        let d_final = self.d_final();
        if proof.layers.len() != self.num_layers() {
            return None;
        }
        let r0 = t.challenge_exts(d_final);
        let r_batch = self.draw_batch(t);
        let cw_val = a.recv(t, LABEL_R4FFT_CW_VAL, &[proof.cw_val]).pop()?;

        let subs = Subspaces::coset(self.d0, self.total_folds + self.final_vars);
        let mut r_cur = r0.clone();
        let mut v_cur = cw_val.clone();

        for (l, lp) in proof.layers.iter().enumerate() {
            let s0 = 2 * l;
            let q_bits = d_final - s0 - 2;
            if lp.rounds.len() != q_bits {
                return None;
            }
            let step0 = self.total_folds + s0;
            let step1 = step0 + 1;
            let r_u0 = r_cur[0];
            let r_u1 = r_cur[1];
            let r_j = &r_cur[2..2 + q_bits];
            let r_b = &r_cur[2 + q_bits..d_final];

            let mut claim = v_cur;
            let mut rho_j = Vec::with_capacity(q_bits);
            for msg in &lp.rounds {
                let [c0, c2, c3, c4]: [A::V; 4] = a.recv(t, LABEL_R4FFT_LAYER, msg).try_into().ok()?;
                let r = t.challenge_ext();
                // `deg4_monomial_next_claim` written out as a linear form in the claim and message.
                let r2 = r.square();
                claim = c0 + claim * r + c2 * (r2 ^ r) + c3 * ((r2 * r) ^ r) + c4 * (r2.square() ^ r);
                rho_j.push(r);
            }

            let basis0 = subs.step_basis(step0);
            let basis1 = subs.step_basis(step1);
            let a_val = rho_j
                .iter()
                .enumerate()
                .fold(r_u0 ^ BinExt::from_gf64(subs.twiddle(step0, 0)), |acc, (u, &rj)| acc ^ rj.mul_gf64(basis0[u + 1]));
            let b_val = rho_j
                .iter()
                .enumerate()
                .fold(BinExt::from_gf64(subs.twiddle(step1, 0)), |acc, (u, &rj)| acc ^ rj.mul_gf64(basis1[u]));
            let u1_k = r_u1.mul_gf64(basis0[0]);
            let b_u1 = b_val ^ r_u1;
            let a_u1k = a_val ^ u1_k;
            let c11 = (a_val * b_u1) ^ (u1_k * (b_val ^ BinExt::ONE));
            let [v00, v01, v10, v11]: [A::V; 4] = a.recv(t, LABEL_R4FFT_FIN, &lp.finals).try_into().ok()?;
            let eq = eq_eval(r_j, &rho_j);
            let rhs = v00.clone() * eq + v01.clone() * (b_u1 * eq) + v10.clone() * (a_u1k * eq) + v11.clone() * (c11 * eq);
            if !a.zero(claim + rhs) {
                return None;
            }

            let beta0 = t.challenge_ext();
            let beta1 = t.challenge_ext();
            let lo = v00 * (BinExt::ONE ^ beta0) + v01 * beta0;
            let hi = v10 * (BinExt::ONE ^ beta0) + v11 * beta0;
            v_cur = lo * (BinExt::ONE ^ beta1) + hi * beta1;

            let mut next_r = Vec::with_capacity(d_final);
            next_r.extend_from_slice(&rho_j);
            next_r.push(beta0);
            next_r.push(beta1);
            next_r.extend_from_slice(r_b);
            r_cur = next_r;
        }

        let r_coeffs: Vec<BinExt> = (0..self.final_vars).map(|k| r_cur[d_final - 1 - k]).collect();
        Some(Radix4FftGkrObligation { r0, r_batch, r_coeffs, cw_val, coeffs_val: v_cur })
    }

    /// Accumulate BOTH planar `CW~(r0)` (`sc_cw`) and `final_coeffs~(r_coeffs)` (`sc_coeffs`)
    /// directly into `w_table`.
    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        ob: &Radix4FftGkrObligation,
        sc_cw: BinExt,
        sc_coeffs: BinExt,
        w_table: &mut (impl WeightSink + ?Sized),
    ) {
        if sc_cw != BinExt::ZERO {
            let cw_off = layout.segment(self.cw_seg).offset;
            let eq_r0 = eq_table(&ob.r0);
            let (pos_stride, limb_stride) = self.strides();
            let eq_batch = eq_table(&ob.r_batch);
            let block_words = 1usize << (self.d_final() + 3);
            w_table.add_extension_product(limb_stride, |add| {
                for (b, &eb) in eq_batch.iter().enumerate() {
                    for (pos, &ep) in eq_r0.iter().enumerate() {
                        let c = sc_cw * eb * ep;
                        if c != BinExt::ZERO {
                            add((cw_off >> 6) + b * block_words + pos * pos_stride, c);
                        }
                    }
                }
            });
        }
        if sc_coeffs != BinExt::ZERO {
            let c_off = layout.segment(self.coeffs_seg).offset + (self.coeffs_sub << (SLOT_BIT_VARS + self.final_vars));
            let eq_rc = eq_table(&ob.r_coeffs);
            let eq_batch = eq_table(&ob.r_batch);
            let block_bits = SLOT_BIT_VARS + self.final_vars;
            w_table.add_extension_product(1, |add| {
                for (b, &eb) in eq_batch.iter().enumerate() {
                    for (c, &ec) in eq_rc.iter().enumerate() {
                        let coeff = sc_coeffs * eb * ec;
                        if coeff != BinExt::ZERO {
                            add((c_off + (b << block_bits) + (c << SLOT_BIT_VARS)) >> 6, coeff);
                        }
                    }
                }
            });
        }
    }

    /// Analytical evaluation at whole-table point `rho` matching [`Self::accumulate_weights`].
    pub fn eval_weight<V>(
        &self,
        layout: &Layout,
        ob: &Radix4FftGkrObligation<V>,
        sc_cw: BinExt,
        sc_coeffs: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        let (position, limb) = self.axes();
        let cw_seg = layout.segment(self.cw_seg);
        let cw_sel = eq_at_index(&rho[cw_seg.vars..], cw_seg.offset >> cw_seg.vars);
        let mut rho_cw_bit = [BinExt::ZERO; 9];
        rho_cw_bit[..6].copy_from_slice(&rho[..6]);
        rho_cw_bit[6..9].copy_from_slice(&rho[limb]);
        let block = cw_seg.vars - self.batch_vars;
        let w_cw = sc_cw
            * cw_sel
            * eq_eval(&ob.r_batch, &rho[block..cw_seg.vars])
            * eq_eval(&ob.r0, &rho[position])
            * tilde_beta_frob(0, &rho_cw_bit);

        let c_seg = layout.segment(self.coeffs_seg);
        let coeff_vars = SLOT_BIT_VARS + self.final_vars;
        let blocks = coeff_vars + self.batch_vars;
        let c_sel = eq_at_index(&rho[c_seg.vars..], c_seg.offset >> c_seg.vars)
            * eq_at_index(&rho[blocks..c_seg.vars], self.coeffs_sub >> self.batch_vars)
            * eq_eval(&ob.r_batch, &rho[coeff_vars..blocks]);
        let w_coeffs = sc_coeffs
            * c_sel
            * tilde_beta_frob(0, &rho[..SLOT_BIT_VARS])
            * eq_eval(&ob.r_coeffs, &rho[SLOT_BIT_VARS..coeff_vars]);
        w_cw ^ w_coeffs
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dsig_binfield::BinTarget;
    use dsig_field::rng::SplitMix64;
    use dsig_slab::{BinExtSystem, SlabProver, SlabVerifier};

    #[test]
    fn additive_fft_gkr_round_trips_and_rejects_tampering() {
        let total_folds = 4usize;
        let final_vars = 6usize;
        let log_inv_rate = 3usize;
        let d_final = final_vars + log_inv_rate;
        let d0 = total_folds + d_final;

        let layout = Layout::new(&[("cw", 6 + d_final + 3), ("coeffs", SLOT_BIT_VARS + final_vars)]).unwrap();
        let co = AdditiveFftCo {
            d0,
            total_folds,
            final_vars,
            log_inv_rate,
            cw_seg: layout.id("cw").unwrap(),
            coeffs_seg: layout.id("coeffs").unwrap(),
            coeffs_sub: 0,
        };

        let mut rng = SplitMix64::new(31415);
        let coeffs: Vec<BinExt> = (0..(1 << final_vars))
            .map(|_| BinExt([(); 5].map(|_| GF2_64(rng.next_u64()))))
            .collect();
        let layers = eval_additive_fft_layers(&coeffs, d0, total_folds, final_vars, log_inv_rate);
        let cw = &layers[0];

        let mut words = vec![0u64; layout.words()];
        // Populate unrelated canopy-style junk in limbs 5..8 of `cw_seg` to prove `AdditiveFftCo` ignores them!
        {
            let cw_seg = &mut words[layout.word_range(co.cw_seg)];
            write_planar_cw(cw_seg, d_final, cw);
            let n = 1 << d_final;
            for x in &mut cw_seg[5 * n..8 * n] {
                *x = 0xDEAD_BEEF_CAFE_BABE;
            }
        }
        {
            let c_seg = &mut words[layout.word_range(co.coeffs_seg)];
            for (i, &c) in coeffs.iter().enumerate() {
                BinExtSystem::write_slot(c_seg, i, c);
            }
        }

        let mut xrng = XofRng::from_seed([9; 32]);
        let mut tp = BinTranscript::new(b"fft-test");
        let mut sp = SlabProver::commit(layout.clone(), words.clone(), BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"fft", &mut tp).unwrap();
        let proof = sp.run(&co, &mut xrng, &mut tp).unwrap();
        let opening = sp.open(&mut tp).unwrap();

        let wire = proof.to_bytes();
        assert_eq!(AdditiveFftProof::from_bytes(&wire).unwrap(), proof);

        let mut tv = BinTranscript::new(b"fft-test");
        let mut sv = SlabVerifier::new(layout.clone(), &opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"fft", &mut tv).unwrap();
        sv.run(&co, &proof, &mut tv).unwrap();
        sv.finish(&opening, &mut tv).unwrap();

        // Corrupt 1 bit of CW[17] and prove honestly -> verifier must reject!
        let mut bad_words = words.clone();
        bad_words[layout.word_range(co.cw_seg).start + 17] ^= 1;
        let mut tp2 = BinTranscript::new(b"fft-test");
        let mut sp2 = SlabProver::commit(layout.clone(), bad_words, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"fft", &mut tp2).unwrap();
        let bad_proof = sp2.run(&co, &mut xrng, &mut tp2).unwrap();
        let bad_opening = sp2.open(&mut tp2).unwrap();
        let mut tv2 = BinTranscript::new(b"fft-test");
        let mut sv2 = SlabVerifier::new(layout, &bad_opening.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"fft", &mut tv2).unwrap();
        let res = sv2.run(&co, &bad_proof, &mut tv2).and_then(|()| sv2.finish(&bad_opening, &mut tv2).map_err(dsig_slab::SlabError::from));
        assert!(res.is_err(), "corrupted CW must be rejected");
    }

    #[test]
    fn radix4_fft_gkr_matches_weights_and_proves_round_trip() {
        for batch_vars in 0..2 {
            radix4_round_trip(batch_vars);
        }
    }

    fn radix4_round_trip(batch_vars: usize) {
        let total_folds = 4usize;
        let final_vars = 6usize;
        let log_inv_rate = 3usize;
        let d_final = final_vars + log_inv_rate;
        let d0 = total_folds + d_final;

        let layout =
            Layout::new(&[("cw", 6 + d_final + 3 + batch_vars), ("coeffs", SLOT_BIT_VARS + final_vars + 1)]).unwrap();
        let spec = Radix4FftGkrSpec {
            order: CodewordOrder::Planar,
            d0,
            total_folds,
            final_vars,
            log_inv_rate,
            cw_seg: layout.id("cw").unwrap(),
            coeffs_seg: layout.id("coeffs").unwrap(),
            coeffs_sub: 0,
            batch_vars,
        };
        assert!(spec.validate(&layout));

        let mut rng = SplitMix64::new(98765);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));
        let mut words = vec![0u64; layout.words()];
        let block_words = 1usize << (d_final + 3);
        let cw = layout.word_range(spec.cw_seg).start;
        for b in 0..1usize << batch_vars {
            let coeffs: Vec<BinExt> = (0..(1 << final_vars)).map(|_| ext()).collect();
            let layers = eval_additive_fft_layers(&coeffs, d0, total_folds, final_vars, log_inv_rate);
            write_planar_cw(&mut words[cw + b * block_words..cw + (b + 1) * block_words], d_final, &layers[0]);
            for (i, &c) in coeffs.iter().enumerate() {
                BinExtSystem::write_slot(&mut words[layout.word_range(spec.coeffs_seg)], (b << final_vars) + i, c);
            }
        }

        let mut tp = BinTranscript::new(b"r4fft-test");
        let (proof, ob_p) = spec.prove(&layout, &words, &mut tp);
        let decoded = Radix4FftGkrProof::from_bytes(&proof.to_bytes()).unwrap();
        assert_eq!(decoded, proof);

        let mut tv = BinTranscript::new(b"r4fft-test");
        let ob_v = spec.verify(&decoded, &mut tv).unwrap();
        assert_eq!(ob_p.cw_val, ob_v.cw_val);
        assert_eq!(ob_p.coeffs_val, ob_v.coeffs_val);

        let (sc_cw, sc_c) = (ext(), ext());
        let mut w_tbl = vec![BinExt::ZERO; 1 << layout.bit_vars()];
        spec.accumulate_weights(&layout, &ob_p, sc_cw, sc_c, &mut w_tbl);
        let rho: Vec<BinExt> = (0..layout.bit_vars()).map(|_| ext()).collect();
        let got = dsig_binfield::poly::mle_eval(&w_tbl, &rho);
        let ana = spec.eval_weight(&layout, &ob_v, sc_cw, sc_c, &rho);
        assert_eq!(got, ana);

        // Check inner product with table bits equals `sc_cw * cw_val ^ sc_c * coeffs_val`.
        let ip: BinExt = (0..(1usize << layout.bit_vars())).fold(BinExt::ZERO, |acc, idx| {
            if ((words[idx >> 6] >> (idx & 63)) & 1) == 1 { acc ^ w_tbl[idx] } else { acc }
        });
        assert_eq!(ip, (sc_cw * ob_p.cw_val) ^ (sc_c * ob_p.coeffs_val));

        if batch_vars == 1 {
            // Each block is bound to its own coefficients: the two
            // codewords exchanged are not the transforms of the blocks.
            let mut swapped = words.clone();
            let (lo, hi) = swapped[cw..cw + 2 * block_words].split_at_mut(block_words);
            lo.swap_with_slice(hi);
            let mut tp = BinTranscript::new(b"r4fft-test");
            let (proof, _) = spec.prove(&layout, &swapped, &mut tp);
            let mut tv = BinTranscript::new(b"r4fft-test");
            assert!(spec.verify(&proof, &mut tv).is_none());
        }
    }
}
