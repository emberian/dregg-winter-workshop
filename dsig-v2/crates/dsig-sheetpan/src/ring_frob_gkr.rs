//! Zero-intermediate-product 5-layer binary-tree degree-3 GKR (`RingFrobGkrSpec`) verifying `[DP24]`
//! `RingFrobCoeffs::eval(r_prime, z_hi, 1)` (`word_vars = 20`, `320` Frobenius summands) directly
//! inside [`crate::unified::UnifiedStepCo`]'s single whole-table inner sumcheck.
//!
//! Replaces the `1,088`-lane flat product table with only **`192` lanes** (`z_hi[0..20]^{2^a}` +
//! Euler trace-dual `s_tab[0..64]` + inputs/output) and **`24` `RowBinExtRow`s**, folding all linear
//! claims (`w_eval`, `t_tab[0..5]`, `s_tab` residue sums, `r_prime[0..20]`, and `z_hi[0..20]^{2^a}`)
//! directly into `UnifiedStepCo`'s single whole-table inner sumcheck with zero extra `prior_claims`.

use crate::weight_sink::WeightSink;
use dsig_binfield::ext::pair_products_c02;
use dsig_binfield::poly::{eq_at_index, eq_eval, eq_table, fold};
use dsig_binfield::{BIN_EXT_BYTES, BinExt, BinTranscript, GF2_64};
use dsig_field::Field;
use dsig_field::sumcheck::{encode_round_evals, verify_rounds};
use dsig_slab::binext_mul::{SLOT_BIT_VARS, tilde_beta_frob};
use dsig_binfield::wire::{Reader, Writer};
use dsig_slab::{Layout, SegId};

use crate::structured::{
    LaneRef, RowBinExtLin, RowBinExtRegion, RowBinExtTerm, eq_range_sum,
    read_quad_rounds, verify_quad_inner, write_quad_rounds,
};
use crate::transcript_tape::{geom_range_weight, pow_ext};

pub const RF_WORD_VARS: usize = 22;
pub const RF_FROB_COUNT: usize = 320;
pub const RF_I_VARS: usize = 9; // 2^9 = 512 >= 320
pub const RF_LANES: usize = 4 * 64; // 256 lanes

/// Layer output-wire counts from top (`L_0`, 1 wire) down to leaves (`L_5`, 22 wires).
pub const RF_LAYER_WIRES: [usize; 6] = [1, 2, 3, 6, 11, 22];

pub const LABEL_RF_W_EVAL: &[u8] = b"dsig-recursion/rf-gkr/w-eval";
pub const LABEL_RF_SC0: &[u8] = b"dsig-recursion/rf-gkr/sc0";
pub const LABEL_RF_SC0_FIN: &[u8] = b"dsig-recursion/rf-gkr/sc0-fin";
pub const LABEL_RF_LAYER: &[u8] = b"dsig-recursion/rf-gkr/layer";
pub const LABEL_RF_LAYER_FIN: &[u8] = b"dsig-recursion/rf-gkr/layer-fin";

/// Static placement of the `192`-lane `RingFrobGkr` table inside a `RowBinExtRegion` (`slot_vars = 3`).
///
/// Lane layout (`base_lane` must be a multiple of `64`):
/// - `base_lane + 0..64`: `slots 0..8` = `z_hi[0..8]^{2^a}` (`a in 0..64`)
/// - `base_lane + 64..128`: `slots 0..8` = `z_hi[8..16]^{2^a}` (`a in 0..64`)
/// - `base_lane + 128..192`:
///   - `slots 0..4`: `z_hi[16..20]^{2^a}` (`a in 0..64`)
///   - `slot 4`: `s_tab[a]` (`a in 0..64`, Euler trace-dual check!)
///   - `slot 5`: `denom[a] = (x_a ^ alpha) * (x_a^2 ^ 1)` (`a in 0..64`)
///   - `slot 6`: `x_a = X^{2^a}` (`a in 0..64`)
///   - `slot 7`: scalar inputs & output:
///     - `a in 0..20`: `r_prime[a]`
///     - `a in 20..25`: `t_tab[a - 20]`
///     - `a == 25`: `alpha`
///     - `a == 26`: `f_alpha = alpha^64 ^ alpha^4 ^ alpha^3 ^ alpha ^ 1`
///     - `a == 27`: `w_eval`
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RingFrobGkrSpec {
    pub seg: SegId,
    pub lane_vars: usize,
    pub base_lane: usize,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingFrobLayerProof {
    /// `9` degree-3 sumcheck rounds (`[p(0), p(X), p(X+1)]`).
    pub rounds: Vec<Vec<BinExt>>,
    /// Claimed evaluations of the child wires (`2, 3, 5, 10, 20` values respectively).
    pub finals: Vec<BinExt>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RingFrobGkrProof {
    pub w_eval: BinExt,
    /// `9` degree-2 rounds for `sum_{i=0..511} C(i) * L_0(i) = w_eval`.
    pub sc0_rounds: Vec<[BinExt; 2]>,
    pub c_val: BinExt,
    pub p_val: BinExt,
    pub t_tab: [BinExt; 5],
    /// `S_m = sum_{a in 0..64, a % 5 == m} eq(r_0_lo, a) * s_tab[a]` (`m in 0..5`).
    pub s_res: [BinExt; 5],
    /// `5` degree-3 binary-tree product GKR layers (`1 -> 2 -> 3 -> 5 -> 10 -> 20`).
    pub layers: Vec<RingFrobLayerProof>,
}

impl RingFrobGkrProof {
    pub fn byte_len(&self) -> usize {
        let l_e: usize = self
            .layers
            .iter()
            .map(|l| l.rounds.iter().map(Vec::len).sum::<usize>() + l.finals.len())
            .sum();
        BIN_EXT_BYTES * (1 + 2 * self.sc0_rounds.len() + 2 + 5 + 5 + l_e)
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut w = Writer::new();
        w.ext(self.w_eval);
        write_quad_rounds(&mut w, &self.sc0_rounds);
        w.exts(&[self.c_val, self.p_val]);
        w.exts(&self.t_tab);
        w.exts(&self.s_res);
        w.count(self.layers.len());
        for l in &self.layers {
            w.rounds(&l.rounds);
            w.count(l.finals.len());
            w.exts(&l.finals);
        }
        w.finish()
    }

    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut r = Reader::new(bytes);
        let w_eval = r.ext()?;
        let sc0_rounds = read_quad_rounds(&mut r)?;
        let c_val = r.ext()?;
        let p_val = r.ext()?;
        let t_tab: [BinExt; 5] = r.exts(5)?.try_into().ok()?;
        let s_res: [BinExt; 5] = r.exts(5)?.try_into().ok()?;
        let nl = r.count()?;
        if nl != 5 {
            return None;
        }
        let mut layers = Vec::with_capacity(5);
        for d in 0..5 {
            let rounds = r.rounds()?;
            let nf = r.count()?;
            if nf != RF_LAYER_WIRES[d + 1] {
                return None;
            }
            let finals = r.exts(nf)?;
            layers.push(RingFrobLayerProof { rounds, finals });
        }
        r.finish()?;
        Some(Self { w_eval, sc0_rounds, c_val, p_val, t_tab, s_res, layers })
    }
}

/// Verified challenges and scalar target produced by [`RingFrobGkrSpec::prove`] / [`RingFrobGkrSpec::verify`]
/// and folded directly into `UnifiedStepCo`'s single whole-table inner sumcheck.
#[derive(Clone, Debug)]
pub struct RingFrobGkrObligation {
    pub r0: Vec<BinExt>,
    pub r5: Vec<BinExt>,
    pub beta_f: BinExt,
    pub beta_rf: BinExt,
    /// Total scalar linear target (including the public `1 * eq_range(r5, 0, 320)` shift).
    pub linear_target: BinExt,
}

impl RingFrobGkrSpec {
    #[inline]
    pub fn z_hi_loc(&self, t: usize) -> (usize, usize) {
        assert!(t < RF_WORD_VARS);
        (self.base_lane + (t / 8) * 64, t % 8)
    }

    #[inline]
    pub fn r_prime_loc(&self, t: usize) -> (usize, usize) {
        assert!(t < RF_WORD_VARS);
        (self.base_lane + 192 + t, 7)
    }

    #[inline]
    pub fn t_tab_loc(&self, m: usize) -> (usize, usize) {
        assert!(m < 5);
        (self.base_lane + 192 + RF_WORD_VARS + m, 7)
    }

    #[inline]
    pub fn alpha_loc(&self) -> (usize, usize) {
        (self.base_lane + 192 + RF_WORD_VARS + 5, 7)
    }

    #[inline]
    pub fn f_alpha_loc(&self) -> (usize, usize) {
        (self.base_lane + 192 + RF_WORD_VARS + 6, 7)
    }

    #[inline]
    pub fn w_eval_loc(&self) -> (usize, usize) {
        (self.base_lane + 192 + RF_WORD_VARS + 7, 7)
    }

    #[inline]
    pub fn s_tab_loc(&self, a: usize) -> (usize, usize) {
        assert!(a < 64);
        (self.base_lane + 192 + a, 4)
    }

    pub fn validate(&self, layout: &Layout) -> bool {
        self.base_lane.is_multiple_of(64)
            && self.lane_vars >= 8
            && self.base_lane + RF_LANES <= (1usize << self.lane_vars)
            && layout
                .segments()
                .get(self.seg.0)
                .is_some_and(|s| s.vars == SLOT_BIT_VARS + 3 + self.lane_vars)
    }

    pub fn append_digest_bytes(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(b"dsig-recursion/rf-gkr-spec/v1");
        for x in [self.seg.0, self.lane_vars, self.base_lane] {
            out.extend_from_slice(&(x as u64).to_le_bytes());
        }
    }

    /// Emit the `24` `RowBinExtRow`s enforcing `z_hi[0..20]^{2^a}` (`20` linear `frob=1` chains)
    /// and Euler's trace-dual identity for all `64` `s_tab[a]` (`4` rows).
    pub fn emit_rows(&self, reg: &mut RowBinExtRegion) {
        assert_eq!(reg.seg, self.seg);
        assert_eq!(reg.slot_vars, 3);
        let base = self.base_lane;

        // 1. `z_hi[0..20]^{2^a}` (`a = 1..64`): 20 linear `frob=1` rows!
        for t in 0..RF_WORD_VARS {
            let blk = t / 8;
            let sl = (t % 8) as u32;
            reg.push_lin(
                base + blk * 64 + 1,
                63,
                RowBinExtLin::same(sl).with_term(RowBinExtTerm {
                    slot: sl,
                    frob: 1,
                    gf64_word: None,
                    lane_ref: LaneRef::Shift(-1),
                }),
            );
        }

        // 2. Euler trace-dual check for `s_tab[0..64]`:
        //    `x_0 = X`, `x_a = x_{a-1}^2` (slot 6), `denom[a] = (x_a ^ alpha) * (x_a^2 ^ 1)` (slot 5),
        //    `s_tab[a] * denom[a] == f_alpha` (slot 4).
        let (al, aslot) = self.alpha_loc();
        let (fl, fslot) = self.f_alpha_loc();
        let alpha_ref = RowBinExtLin::zero().with_term(RowBinExtTerm {
            slot: aslot as u32,
            frob: 0,
            gf64_word: None,
            lane_ref: LaneRef::Fixed(al as u32),
        });
        let f_alpha_ref = RowBinExtLin::zero().with_term(RowBinExtTerm {
            slot: fslot as u32,
            frob: 0,
            gf64_word: None,
            lane_ref: LaneRef::Fixed(fl as u32),
        });
        reg.push_lin(
            base + 192,
            1,
            RowBinExtLin::same(6).with_const(BinExt::from_gf64(GF2_64(2))),
        );
        reg.push_lin(
            base + 192 + 1,
            63,
            RowBinExtLin::same(6).with_term(RowBinExtTerm {
                slot: 6,
                frob: 1,
                gf64_word: None,
                lane_ref: LaneRef::Shift(-1),
            }),
        );
        reg.push_mul(
            base + 192,
            64,
            alpha_ref.with_term(RowBinExtTerm::same(6)),
            RowBinExtLin::constant(BinExt::ONE).with_term(RowBinExtTerm::same_frob(6, 1)),
            RowBinExtLin::same(5),
        );
        reg.push_mul(base + 192, 64, RowBinExtLin::same(4), RowBinExtLin::same(5), f_alpha_ref);
    }

    /// Fill all `192` lanes of `RingFrobGkrSpec` in `seg_words`, returning `w_eval`.
    pub fn fill(
        &self,
        seg_words: &mut [u64],
        alpha: BinExt,
        r_prime: &[BinExt],
        z_hi: &[BinExt],
        s_tab: &[BinExt; 64],
        t_tab: &[BinExt; 5],
    ) -> BinExt {
        assert_eq!(r_prime.len(), RF_WORD_VARS);
        assert_eq!(z_hi.len(), RF_WORD_VARS);
        let base = self.base_lane;

        // Write `z_hi[0..20]^{2^a}`.
        let mut z_pows = [[BinExt::ZERO; RF_WORD_VARS]; 64];
        for t in 0..RF_WORD_VARS {
            let mut cur = z_hi[t];
            for a in 0..64 {
                z_pows[a][t] = cur;
                RowBinExtRegion::write_slot(seg_words, 3, base + (t / 8) * 64 + a, t % 8, cur);
                cur = cur.square();
            }
        }

        // Write `s_tab`, `x_a`, `denom`, `r_prime`, `t_tab`, `alpha`, `f_alpha`.
        let a2 = alpha.square();
        let a3 = a2 * alpha;
        let a4 = a2.square();
        let mut a64 = a4;
        for _ in 0..4 {
            a64 = a64.square();
        }
        let f_alpha = a64 ^ a4 ^ a3 ^ alpha ^ BinExt::ONE;
        let mut xa = BinExt::from_gf64(GF2_64(2));
        for a in 0..64 {
            let denom = (xa ^ alpha) * (xa.square() ^ BinExt::ONE);
            RowBinExtRegion::write_slot(seg_words, 3, base + 192 + a, 4, s_tab[a]);
            RowBinExtRegion::write_slot(seg_words, 3, base + 192 + a, 5, denom);
            RowBinExtRegion::write_slot(seg_words, 3, base + 192 + a, 6, xa);
            xa = xa.square();
        }
        for t in 0..RF_WORD_VARS {
            let (l, s) = self.r_prime_loc(t);
            RowBinExtRegion::write_slot(seg_words, 3, l, s, r_prime[t]);
        }
        for m in 0..5 {
            let (l, s) = self.t_tab_loc(m);
            RowBinExtRegion::write_slot(seg_words, 3, l, s, t_tab[m]);
        }
        let (al, aslot) = self.alpha_loc();
        RowBinExtRegion::write_slot(seg_words, 3, al, aslot, alpha);
        let (fl, fslot) = self.f_alpha_loc();
        RowBinExtRegion::write_slot(seg_words, 3, fl, fslot, f_alpha);

        // Compute `w_eval` directly.
        let mut w_eval = BinExt::ZERO;
        for a in 0..64 {
            for b in 0..5 {
                let c_val = s_tab[a] * t_tab[(a + 5 - b) % 5];
                let mut prod = BinExt::ONE;
                for t in 0..RF_WORD_VARS {
                    let mut z = z_pows[a][t];
                    for _ in 0..(64 * b) {
                        z = z.square();
                    }
                    prod *= BinExt::ONE ^ r_prime[t] ^ z;
                }
                w_eval ^= c_val * prod;
            }
        }
        let (wl, wslot) = self.w_eval_loc();
        RowBinExtRegion::write_slot(seg_words, 3, wl, wslot, w_eval);
        w_eval
    }

    /// Run prover rounds and return `(proof, obligation)` for folding into `UnifiedStepCo`.
    pub fn prove(
        &self,
        layout: &Layout,
        words: &[u64],
        t: &mut BinTranscript,
    ) -> (RingFrobGkrProof, RingFrobGkrObligation) {
        let sw = &words[layout.word_range(self.seg)];
        let base = self.base_lane;

        let mut r_prime = [BinExt::ZERO; RF_WORD_VARS];
        for k in 0..RF_WORD_VARS {
            let (l, s) = self.r_prime_loc(k);
            r_prime[k] = RowBinExtRegion::read_slot(sw, 3, l, s);
        }
        let mut t_tab = [BinExt::ZERO; 5];
        for m in 0..5 {
            let (l, s) = self.t_tab_loc(m);
            t_tab[m] = RowBinExtRegion::read_slot(sw, 3, l, s);
        }
        let mut s_tab = [BinExt::ZERO; 64];
        for a in 0..64 {
            let (l, s) = self.s_tab_loc(a);
            s_tab[a] = RowBinExtRegion::read_slot(sw, 3, l, s);
        }
        let (wl, wslot) = self.w_eval_loc();
        let w_eval = RowBinExtRegion::read_slot(sw, 3, wl, wslot);

        // Materialize all 6 binary-tree layers (`L_5` down to `L_0`) over `512` points (`320..512` zero).
        let mut l5 = vec![vec![BinExt::ZERO; 1 << RF_I_VARS]; RF_WORD_VARS];
        for k in 0..RF_WORD_VARS {
            let one_rp = BinExt::ONE ^ r_prime[k];
            for a in 0..64 {
                let mut z = RowBinExtRegion::read_slot(sw, 3, base + (k / 8) * 64 + a, k % 8);
                for b in 0..5 {
                    l5[k][a + 64 * b] = one_rp ^ z;
                    if b < 4 {
                        for _ in 0..64 {
                            z = z.square();
                        }
                    }
                }
            }
        }
        let mul_wires = |a: &[BinExt], b: &[BinExt]| -> Vec<BinExt> {
            a.iter().zip(b).map(|(&x, &y)| x * y).collect()
        };
        let next_layer = |prev: &[Vec<BinExt>]| -> Vec<Vec<BinExt>> {
            let n_pairs = prev.len() / 2;
            let mut out: Vec<Vec<BinExt>> = (0..n_pairs)
                .map(|k| mul_wires(&prev[2 * k], &prev[2 * k + 1]))
                .collect();
            if (prev.len() & 1) == 1 {
                out.push(prev[2 * n_pairs].clone());
            }
            out
        };
        let l4 = next_layer(&l5);
        let l3 = next_layer(&l4);
        let l2 = next_layer(&l3);
        let l1 = next_layer(&l2);
        let l0 = next_layer(&l1);
        let all_layers: [Vec<Vec<BinExt>>; 6] = [l0, l1, l2, l3, l4, l5];

        // Build `C(a + 64*b) = s_tab[a] * t_tab[(a + 5 - b) % 5]`.
        let mut c_tbl = vec![BinExt::ZERO; 1 << RF_I_VARS];
        for a in 0..64 {
            for b in 0..5 {
                c_tbl[a + 64 * b] = s_tab[a] * t_tab[(a + 5 - b) % 5];
            }
        }

        // 1. Absorb `w_eval` and run `sc0` (`9` deg-2 rounds: `sum_i C(i) * L_0[0](i) = w_eval`).
        t.absorb_ext(LABEL_RF_W_EVAL, &[w_eval]);
        let mut c_cur = c_tbl;
        let mut p_cur = all_layers[0][0].clone();
        let mut sc0_rounds = Vec::with_capacity(RF_I_VARS);
        let mut r0 = Vec::with_capacity(RF_I_VARS);
        for _ in 0..RF_I_VARS {
            let [c0, c2] = pair_products_c02(&c_cur, &p_cur);
            t.absorb_ext(LABEL_RF_SC0, &[c0, c2]);
            let r = t.challenge_ext();
            sc0_rounds.push([c0, c2]);
            r0.push(r);
            c_cur = fold(&c_cur, r);
            p_cur = fold(&p_cur, r);
        }
        let c_val = c_cur[0];
        let p_val = p_cur[0];

        // Compute `s_res[m] = sum_{a: a%5 == m} eq(r0_lo, a) * s_tab[a]`.
        let eq_r0_lo = eq_table(&r0[..6]);
        let mut s_res = [BinExt::ZERO; 5];
        for a in 0..64 {
            s_res[a % 5] ^= eq_r0_lo[a] * s_tab[a];
        }
        let mut sc0_fin = Vec::with_capacity(12);
        sc0_fin.push(c_val);
        sc0_fin.push(p_val);
        sc0_fin.extend_from_slice(&t_tab);
        sc0_fin.extend_from_slice(&s_res);
        t.absorb_ext(LABEL_RF_SC0_FIN, &sc0_fin);

        // 2. Five degree-3 GKR layers (`d = 0..5`: `L_d` reduced to `L_{d+1}`).
        let x2 = BinExt::domain_node(2);
        let x3 = BinExt::domain_node(3);
        let mut cur_r = r0.clone();
        let mut cur_vals = vec![p_val];
        let mut layers = Vec::with_capacity(5);

        for d in 0..5usize {
            let n_out = RF_LAYER_WIRES[d];
            let n_in = RF_LAYER_WIRES[d + 1];
            let n_pairs = n_in / 2;
            let has_pass = (n_in & 1) == 1;
            debug_assert_eq!(n_out, n_pairs + usize::from(has_pass));

            let gamma = if n_out > 1 { t.challenge_ext() } else { BinExt::ONE };
            let mut g_pows = Vec::with_capacity(n_out);
            let mut gp = BinExt::ONE;
            for _ in 0..n_out {
                g_pows.push(gp);
                gp *= gamma;
            }
            let _ = &cur_vals;

            let mut e_tbl = eq_table(&cur_r);
            let mut wires: Vec<Vec<BinExt>> = all_layers[d + 1].clone();
            let mut rounds = Vec::with_capacity(RF_I_VARS);
            let mut next_r = Vec::with_capacity(RF_I_VARS);

            for _ in 0..RF_I_VARS {
                let half = e_tbl.len() / 2;
                let (mut s0, mut s1, mut s2, mut s3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                for k in 0..half {
                    let (e0, e1) = (e_tbl[2 * k], e_tbl[2 * k + 1]);
                    let de = e0 ^ e1;
                    let e2 = e0 ^ (x2 * de);
                    let e3 = e0 ^ (x3 * de);

                    let (mut v0, mut v1, mut v2, mut v3) = (BinExt::ZERO, BinExt::ZERO, BinExt::ZERO, BinExt::ZERO);
                    for p in 0..n_pairs {
                        let gp = g_pows[p];
                        let (a0, a1) = (wires[2 * p][2 * k], wires[2 * p][2 * k + 1]);
                        let (b0, b1) = (wires[2 * p + 1][2 * k], wires[2 * p + 1][2 * k + 1]);
                        let (da, db) = (a0 ^ a1, b0 ^ b1);
                        v0 ^= gp * (a0 * b0);
                        v1 ^= gp * (a1 * b1);
                        v2 ^= gp * ((a0 ^ (x2 * da)) * (b0 ^ (x2 * db)));
                        v3 ^= gp * ((a0 ^ (x3 * da)) * (b0 ^ (x3 * db)));
                    }
                    if has_pass {
                        let gp = g_pows[n_pairs];
                        let (p0, p1) = (wires[2 * n_pairs][2 * k], wires[2 * n_pairs][2 * k + 1]);
                        let dp = p0 ^ p1;
                        v0 ^= gp * p0;
                        v1 ^= gp * p1;
                        v2 ^= gp * (p0 ^ (x2 * dp));
                        v3 ^= gp * (p0 ^ (x3 * dp));
                    }
                    s0 ^= e0 * v0;
                    s1 ^= e1 * v1;
                    s2 ^= e2 * v2;
                    s3 ^= e3 * v3;
                }
                let msg = encode_round_evals(&[s0, s1, s2, s3]);
                t.absorb_ext(LABEL_RF_LAYER, &msg);
                let r = t.challenge_ext();
                rounds.push(msg);
                next_r.push(r);
                e_tbl = fold(&e_tbl, r);
                for w in &mut wires {
                    *w = fold(w, r);
                }
            }
            let finals: Vec<BinExt> = wires.iter().map(|w| w[0]).collect();
            t.absorb_ext(LABEL_RF_LAYER_FIN, &finals);
            layers.push(RingFrobLayerProof { rounds, finals: finals.clone() });
            cur_r = next_r;
            cur_vals = finals;
        }

        let r5 = cur_r;
        let f_vals = &cur_vals;
        let beta_f = t.challenge_ext();
        let beta_rf = t.challenge_ext();
        let linear_target = Self::compute_linear_target(w_eval, &t_tab, &s_res, f_vals, &r5, beta_f, beta_rf);

        (
            RingFrobGkrProof { w_eval, sc0_rounds, c_val, p_val, t_tab, s_res, layers },
            RingFrobGkrObligation { r0, r5, beta_f, beta_rf, linear_target },
        )
    }

    /// Compute the scalar target for the combined linear obligation on `z_seg` (includes the public
    /// `eq_range(r5, 0, 320) * geom_sum(beta_f, 20)` constant shift from `1 ^ r'_t ^ z_t^{2^i}`).
    pub fn compute_linear_target(
        w_eval: BinExt,
        t_tab: &[BinExt; 5],
        s_res: &[BinExt; 5],
        f_vals: &[BinExt],
        r5: &[BinExt],
        beta_f: BinExt,
        beta_rf: BinExt,
    ) -> BinExt {
        assert_eq!(f_vals.len(), RF_WORD_VARS);
        let mut target = w_eval;
        let mut bp = beta_rf;
        for &tv in t_tab {
            target ^= bp * tv;
            bp *= beta_rf;
        }
        for &sv in s_res {
            target ^= bp * sv;
            bp *= beta_rf;
        }
        // `bp == beta_rf^{11}`.
        let mut f_batch = BinExt::ZERO;
        let mut bf = BinExt::ONE;
        let mut bf_sum = BinExt::ZERO;
        for &fv in f_vals {
            f_batch ^= bf * fv;
            bf_sum ^= bf;
            bf *= beta_f;
        }
        let eq_r5_320 = eq_range_sum(r5, 0, RF_FROB_COUNT);
        // `sum_t bf^t * (1 ^ r'_t ^ z_t^{2^i}) = eq_r5_320 * bf_sum ^ witness_part`,
        // so `witness_part == f_batch ^ (eq_r5_320 * bf_sum)`.
        target ^= bp * (f_batch ^ (eq_r5_320 * bf_sum));
        target
    }

    /// Verify all GKR rounds and return the linear obligation for folding into `UnifiedStepCo`.
    pub fn verify(&self, proof: &RingFrobGkrProof, t: &mut BinTranscript) -> Option<RingFrobGkrObligation> {
        if proof.sc0_rounds.len() != RF_I_VARS || proof.layers.len() != 5 {
            return None;
        }
        t.absorb_ext(LABEL_RF_W_EVAL, &[proof.w_eval]);
        let (r0, f0) = verify_quad_inner(proof.w_eval, &proof.sc0_rounds, RF_I_VARS, LABEL_RF_SC0, t)?;
        let mut sc0_fin = Vec::with_capacity(12);
        sc0_fin.push(proof.c_val);
        sc0_fin.push(proof.p_val);
        sc0_fin.extend_from_slice(&proof.t_tab);
        sc0_fin.extend_from_slice(&proof.s_res);
        t.absorb_ext(LABEL_RF_SC0_FIN, &sc0_fin);

        if f0 != proof.c_val * proof.p_val {
            return None;
        }
        let eq_r0_hi = eq_table(&r0[6..9]);
        let mut c_check = BinExt::ZERO;
        for m in 0..5usize {
            let mut t_mix = BinExt::ZERO;
            for b in 0..5usize {
                t_mix ^= eq_r0_hi[b] * proof.t_tab[(m + 5 - b) % 5];
            }
            c_check ^= proof.s_res[m] * t_mix;
        }
        if proof.c_val != c_check {
            return None;
        }

        let mut cur_r = r0.clone();
        let mut cur_vals = vec![proof.p_val];
        for (d, lp) in proof.layers.iter().enumerate() {
            let n_out = RF_LAYER_WIRES[d];
            let n_in = RF_LAYER_WIRES[d + 1];
            let n_pairs = n_in / 2;
            let has_pass = (n_in & 1) == 1;
            if lp.finals.len() != n_in {
                return None;
            }
            let gamma = if n_out > 1 { t.challenge_ext() } else { BinExt::ONE };
            let mut claim = BinExt::ZERO;
            let mut gp = BinExt::ONE;
            for &v in &cur_vals {
                claim ^= gp * v;
                gp *= gamma;
            }
            let (next_r, f_d) = verify_rounds(t, LABEL_RF_LAYER, claim, &lp.rounds, RF_I_VARS, 3)?;
            t.absorb_ext(LABEL_RF_LAYER_FIN, &lp.finals);

            let mut rhs_inner = BinExt::ZERO;
            gp = BinExt::ONE;
            for p in 0..n_pairs {
                rhs_inner ^= gp * (lp.finals[2 * p] * lp.finals[2 * p + 1]);
                gp *= gamma;
            }
            if has_pass {
                rhs_inner ^= gp * lp.finals[2 * n_pairs];
            }
            if f_d != eq_eval(&cur_r, &next_r) * rhs_inner {
                return None;
            }
            cur_r = next_r;
            cur_vals = lp.finals.clone();
        }

        let r5 = cur_r;
        let beta_f = t.challenge_ext();
        let beta_rf = t.challenge_ext();
        let linear_target =
            Self::compute_linear_target(proof.w_eval, &proof.t_tab, &proof.s_res, &cur_vals, &r5, beta_f, beta_rf);
        Some(RingFrobGkrObligation { r0, r5, beta_f, beta_rf, linear_target })
    }

    /// Accumulate all linear bit weights into `w_table` (`1 << layout.bit_vars()`).
    pub fn accumulate_weights(
        &self,
        layout: &Layout,
        ob: &RingFrobGkrObligation,
        scale: BinExt,
        w_table: &mut (impl WeightSink + ?Sized),
    ) {
        if scale == BinExt::ZERO {
            return;
        }
        let seg_bit_start = layout.segment(self.seg).offset;
        let base = self.base_lane;
        // A slot's Frobenius image weighs bit `64 k + j` by `coeff (Y^{2^f})^k (X^{2^f})^j`: five
        // word terms under the X basis of `f mod 64`, all slots gathered for one pass per `f`.
        let mut frob_words: Vec<(usize, u16, BinExt)> = Vec::new();
        let mut y_pows: Vec<(usize, [BinExt; 5])> = Vec::new();
        let mut add_slot = |lane: usize, slot: usize, frob: u16, coeff: BinExt| {
            if coeff == BinExt::ZERO {
                return;
            }
            let word = (seg_bit_start + (((lane << 3) | slot) << SLOT_BIT_VARS)) >> 6;
            let f = frob as usize % 320;
            let y = match y_pows.iter().find(|(g, _)| *g == f) {
                Some(&(_, y)) => y,
                None => {
                    let y = crate::unified::frob_y_powers(f);
                    y_pows.push((f, y));
                    y
                }
            };
            for (k, &yk) in y.iter().enumerate() {
                frob_words.push((word + k, (f & 63) as u16, coeff * yk));
            }
        };

        // 1. `w_eval` (`scale * 1`).
        let (wl, ws) = self.w_eval_loc();
        add_slot(wl, ws, 0, scale);

        // 2. `t_tab[0..5]` (`scale * beta_rf^{1+m}`).
        let mut bp = scale * ob.beta_rf;
        for m in 0..5 {
            let (tl, ts) = self.t_tab_loc(m);
            add_slot(tl, ts, 0, bp);
            bp *= ob.beta_rf;
        }

        // 3. `s_res[0..5]` on `s_tab[a]` (`scale * beta_rf^{6 + (a%5)} * eq(r0_lo, a)`).
        let mut s_scales = [BinExt::ZERO; 5];
        for ss in &mut s_scales {
            *ss = bp;
            bp *= ob.beta_rf;
        }
        let eq_r0_lo = eq_table(&ob.r0[..6]);
        for a in 0..64 {
            let (sl, sslot) = self.s_tab_loc(a);
            add_slot(sl, sslot, 0, s_scales[a % 5] * eq_r0_lo[a]);
        }

        // 4. `r_prime[0..20]` (`bp * eq_range(r5, 0, 320) * beta_f^t`) and
        //    `z_hi[0..20]^{2^a}` (`bp * beta_f^t * eq(r5_lo, a) * sum_{b=0..4} eq(r5_hi, b) * frob(64*b)`).
        let eq_r5_320 = eq_range_sum(&ob.r5, 0, RF_FROB_COUNT);
        let eq_r5_lo = eq_table(&ob.r5[..6]);
        let eq_r5_hi = eq_table(&ob.r5[6..9]);
        let mut bf = BinExt::ONE;
        for t in 0..RF_WORD_VARS {
            let (rl, rs) = self.r_prime_loc(t);
            add_slot(rl, rs, 0, bp * eq_r5_320 * bf);
            let z_blk = t / 8;
            let z_sl = t % 8;
            for a in 0..64 {
                let c_a = bp * bf * eq_r5_lo[a];
                for b in 0..5 {
                    add_slot(base + z_blk * 64 + a, z_sl, (64 * b) as u16, c_a * eq_r5_hi[b]);
                }
            }
            bf *= ob.beta_f;
        }
        crate::unified::add_frob_words(w_table, frob_words);
    }

    /// Exact closed-form analytical weight at `rho` matching [`Self::accumulate_weights`].
    pub fn eval_weight(
        &self,
        layout: &Layout,
        ob: &RingFrobGkrObligation,
        scale: BinExt,
        rho: &[BinExt],
    ) -> BinExt {
        if scale == BinExt::ZERO {
            return BinExt::ZERO;
        }
        let seg = layout.segment(self.seg);
        let sel = seg.offset >> seg.vars;
        let seg_sel = eq_at_index(&rho[seg.vars..], sel);

        let rho_bit = &rho[..SLOT_BIT_VARS];
        let rho_slot = &rho[SLOT_BIT_VARS..SLOT_BIT_VARS + 3];
        let rho_lane = &rho[SLOT_BIT_VARS + 3..seg.vars];
        let eq_slot = eq_table(rho_slot);
        let beta_0 = tilde_beta_frob(0, rho_bit);

        let b_hi = self.base_lane >> 6;
        let eq_lane_hi_0 = eq_at_index(&rho_lane[6..], b_hi);
        let eq_lane_hi_1 = eq_at_index(&rho_lane[6..], b_hi + 1);
        let eq_lane_hi_2 = eq_at_index(&rho_lane[6..], b_hi + 2);
        let eq_lane_hi_3 = eq_at_index(&rho_lane[6..], b_hi + 3);

        // 1. `w_eval` + `t_tab[0..5]` (all in `slot 7`, block `b_hi + 3`).
        let mut slot7_acc = eq_at_index(&rho_lane[..6], RF_WORD_VARS + 7);
        let mut bp = ob.beta_rf;
        for m in 0..5 {
            slot7_acc ^= bp * eq_at_index(&rho_lane[..6], RF_WORD_VARS + m);
            bp *= ob.beta_rf;
        }

        // 2. `s_res[0..5]` on `s_tab[a]` (`slot 4`, block `b_hi + 3`).
        let mut s_scales = [BinExt::ZERO; 5];
        for ss in &mut s_scales {
            *ss = bp;
            bp *= ob.beta_rf;
        }
        // `bp == beta_rf^{11}`.
        let eq_r0_lo = eq_table(&ob.r0[..6]);
        let eq_rho_lo = eq_table(&rho_lane[..6]);
        let mut s_acc = BinExt::ZERO;
        for a in 0..64 {
            s_acc ^= s_scales[a % 5] * (eq_r0_lo[a] * eq_rho_lo[a]);
        }

        // 3. `r_prime[0..RF_WORD_VARS]` (`slot 7`, block `b_hi + 3`, lanes `0..RF_WORD_VARS`).
        let eq_r5_320 = eq_range_sum(&ob.r5, 0, RF_FROB_COUNT);
        let g_rp = geom_range_weight(ob.beta_f, &rho_lane[..6], 0, RF_WORD_VARS);
        slot7_acc ^= bp * eq_r5_320 * g_rp;

        let mut acc = beta_0 * eq_lane_hi_3 * ((eq_slot[7] * slot7_acc) ^ (eq_slot[4] * s_acc));

        // 4. `z_hi[0..RF_WORD_VARS]^{2^a}` across blocks `b_hi + 0, 1, 2`.
        let eq_r5_hi = eq_table(&ob.r5[6..9]);
        let mut frob_mix = eq_r5_hi[0] * beta_0;
        for b in 1..5 {
            frob_mix ^= eq_r5_hi[b] * tilde_beta_frob((64 * b) as u16, rho_bit);
        }
        let eq_r5_lo_dot = eq_eval(&ob.r5[..6], &rho_lane[..6]);
        let bf8 = pow_ext(ob.beta_f, 8);
        let bf16 = bf8.square();
        let g_slot_8 = geom_range_weight(ob.beta_f, rho_slot, 0, 8);
        let g_slot_rem = geom_range_weight(ob.beta_f, rho_slot, 0, RF_WORD_VARS - 16);
        let z_slot_lane = (eq_lane_hi_0 * g_slot_8)
            ^ (bf8 * eq_lane_hi_1 * g_slot_8)
            ^ (bf16 * eq_lane_hi_2 * g_slot_rem);
        acc ^= bp * frob_mix * eq_r5_lo_dot * z_slot_lane;

        scale * seg_sel * acc
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::gadgets::extract_ring_frob_factors;
    use crate::unified::{UnifiedStepCo, UnifiedStepSpec};
    use dsig_binfield::pcs::{RingFrobCoeffs, powers_alpha};
    use dsig_binfield::{BinTarget, BinTranscript};
    use dsig_field::rng::{SplitMix64, XofRng};
    use dsig_slab::{Bits, Layout, SlabProver, SlabVerifier};

    #[test]
    fn ring_frob_gkr_matches_reference_and_proves_inside_unified_step_co() {
        let mut rng = SplitMix64::new(0xF0B0_2026);
        let mut ext = || BinExt([(); 5].map(|_| GF2_64(rng.next_u64())));

        let alpha = ext();
        let pows = powers_alpha(alpha);
        let frob_ref = RingFrobCoeffs::new(&pows);
        let (s_tab, t_tab) = extract_ring_frob_factors(&pows);
        let r_prime: Vec<BinExt> = (0..RF_WORD_VARS).map(|_| ext()).collect();
        let z_hi: Vec<BinExt> = (0..RF_WORD_VARS).map(|_| ext()).collect();
        let exp_w = frob_ref.eval(&r_prime, &z_hi, BinExt::ONE);

        // Segment `rf`: 512 lanes x 8 slots (`vars = 9 + 3 + 9 = 21`).
        let layout = Layout::new(&[("rf", 21)]).unwrap();
        let rf_seg = layout.id("rf").unwrap();
        let rf_spec = RingFrobGkrSpec { seg: rf_seg, lane_vars: 9, base_lane: 64 };
        assert!(rf_spec.validate(&layout));

        let mut reg = RowBinExtRegion::new(rf_seg, 9, 3);
        rf_spec.emit_rows(&mut reg);
        assert_eq!(reg.rows.len(), RF_WORD_VARS + 4);

        let mut words = vec![0u64; layout.words()];
        let got_w = rf_spec.fill(&mut words[layout.word_range(rf_seg)], alpha, &r_prime, &z_hi, &s_tab, &t_tab);
        assert_eq!(got_w, exp_w);

        // Standalone prove/verify + weight-table consistency check.
        let mut tp = BinTranscript::new(b"rf-gkr-test");
        let (proof, ob_p) = rf_spec.prove(&layout, &words, &mut tp);
        let wire = proof.to_bytes();
        let decoded = RingFrobGkrProof::from_bytes(&wire).unwrap();
        assert_eq!(decoded, proof);

        let mut tv = BinTranscript::new(b"rf-gkr-test");
        let ob_v = rf_spec.verify(&decoded, &mut tv).unwrap();
        assert_eq!(ob_p.linear_target, ob_v.linear_target);

        let mut w_tbl = vec![BinExt::ZERO; 1 << layout.bit_vars()];
        let scale = ext();
        rf_spec.accumulate_weights(&layout, &ob_p, scale, &mut w_tbl);
        let rho: Vec<BinExt> = (0..layout.bit_vars()).map(|_| ext()).collect();
        let got_eval = dsig_binfield::poly::mle_eval(&w_tbl, &rho);
        let ana_eval = rf_spec.eval_weight(&layout, &ob_v, scale, &rho);
        assert_eq!(got_eval, ana_eval);

        // Full SlabProver / SlabVerifier proof folded inside `UnifiedStepCo`!
        let spec = UnifiedStepSpec {
            word_regions: vec![],
            binext_regions: vec![reg],
            link_ranges: vec![],
            link_triples: vec![],
            dynamic_positions: vec![],
            min_link_dims: [0; 3],
            bshout: None,
            ring_frob: Some(rf_spec),
            fft_gkr: None,
            transcript: None,
            squeeze: None,
        };
        spec.check_witness(&Bits { layout: &layout, words: &words }, &[]).unwrap();

        let mut xrng = XofRng::from_seed([77; 32]);
        let mut tp2 = BinTranscript::new(b"rf-uni");
        let mut sp = SlabProver::commit(layout.clone(), words, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"rf", &mut tp2).unwrap();
        let uni = UnifiedStepCo { spec: &spec, vk_digest: [0x11; 50], dynamic_values: &[], prior_claims: &[], bound: false };
        let uproof = sp.run(&uni, &mut xrng, &mut tp2).unwrap();
        let op = sp.open(&mut tp2).unwrap();

        let mut tv2 = BinTranscript::new(b"rf-uni");
        let mut sv = SlabVerifier::new(layout, &op.commitment, BinTarget::Everyday80, dsig_binfield::Destination::Chain, b"rf", &mut tv2).unwrap();
        sv.run(&uni, &uproof, &mut tv2).unwrap();
        sv.finish(&op, &mut tv2).unwrap();
    }
}
