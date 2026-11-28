//! Committed `Libra` univariate-sum sumcheck masking packed into `aux_whir` and verified via
//! [`dsig_field::sumcheck`] + Kronecker basis projection.

use std::sync::OnceLock;

use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{prover_round, verifier_round};
use dsig_field::{Ext5, Fp, Transcript, par, poly};
use dsig_whir::domain::pow_point;
use dsig_whir::{stack_columns, stacked_point};

use crate::params::{CoupledSumcheckProof, LIBRA_SLOT_VARS, RingSwitchError};

const ROUND_LABEL: &[u8] = b"dsig-rs/sc-round";

pub fn pad_point(mut pt: Vec<Ext5>, target_vars: usize) -> Vec<Ext5> {
    pt.resize(target_vars, Ext5::ZERO);
    pt
}

fn slot_pow_point(x: Ext5, ell: usize) -> [Ext5; LIBRA_SLOT_VARS] {
    let mut p = [Ext5::ZERO; LIBRA_SLOT_VARS];
    for (slot, val) in p.iter_mut().zip(pow_point(x, ell)) {
        *slot = val;
    }
    p
}

/// Kronecker evaluation coordinates `(z_0, z_1, z_2)` and inverse scale `s^-1` satisfying
/// `s * eq((z_0, z_1, z_2), limb) == X^limb` for all `limb in 0..8` in `Ext5 = F_p[X]/(X^5 - X - 5)`.
/// Discharges all 5 base-field limbs `sum_{limb=0..4} X^limb * M(limb, row_pt) = g_i(r_i)` via ONE
/// multilinear evaluation claim on `aux_whir` instead of 5 separate limb openings.
fn limb_kronecker_coords() -> &'static ([Ext5; 3], Ext5) {
    static KRON: OnceLock<([Ext5; 3], Ext5)> = OnceLock::new();
    KRON.get_or_init(|| {
        let x1 = Ext5([Fp::ZERO, Fp::ONE, Fp::ZERO, Fp::ZERO, Fp::ZERO]);
        let x2 = x1.square();
        let x4 = x2.square();
        let d0 = Ext5::ONE + x1;
        let d1 = Ext5::ONE + x2;
        let d2 = Ext5::ONE + x4;
        let coords = [x1 * d0.inverse(), x2 * d1.inverse(), x4 * d2.inverse()];
        let s_inv = (d0 * d1 * d2).inverse();
        (coords, s_inv)
    })
}

fn libra_combined_claim_in_aux(
    slot: usize,
    slot_vars: usize,
    pt4: &[Ext5; LIBRA_SLOT_VARS],
    aux_col_vars: usize,
    libra_col_ord: usize,
    total_aux_cols: usize,
    aux_whir_vars: usize,
) -> (Vec<Ext5>, Ext5) {
    let (z_limbs, s_inv) = limb_kronecker_coords();
    let mut in_libra = Vec::with_capacity(LIBRA_SLOT_VARS + slot_vars + 3);
    in_libra.extend_from_slice(pt4);
    for b in 0..slot_vars {
        in_libra.push(Ext5::from_u64(((slot >> b) & 1) as u64));
    }
    in_libra.extend_from_slice(z_limbs);
    let in_col = pad_point(in_libra, aux_col_vars);
    let full = pad_point(stacked_point(libra_col_ord, total_aux_cols, &in_col), aux_whir_vars);
    (full, *s_inv)
}

pub struct LibraMaskBank {
    limbs: [Vec<Fp>; 5],
    slot_vars: usize,
    aux_col_vars: usize,
    libra_col_ord: usize,
    total_aux_cols: usize,
    aux_whir_vars: usize,
}

impl LibraMaskBank {
    /// Sample `Libra` mask limbs and pack them as a single `2^aux_col_vars` column for `aux_whir`.
    pub fn sample_packed_column(
        total_rounds: usize,
        aux_col_vars: usize,
        libra_col_ord: usize,
        total_aux_cols: usize,
        aux_whir_vars: usize,
        rng: &mut XofRng,
    ) -> (Self, Vec<Fp>) {
        let slots = total_rounds.max(1).next_power_of_two();
        let slot_vars = slots.trailing_zeros() as usize;
        let sub_len = 1usize << (LIBRA_SLOT_VARS + slot_vars);
        let limbs: [Vec<Fp>; 5] = core::array::from_fn(|_| (0..sub_len).map(|_| rng.fp()).collect());
        let slices: Vec<&[Fp]> = limbs.iter().map(|c| c.as_slice()).collect();
        let mut col = stack_columns(&slices);
        assert!(col.len() <= (1usize << aux_col_vars));
        col.resize(1usize << aux_col_vars, Fp::ZERO);
        (
            Self { limbs, slot_vars, aux_col_vars, libra_col_ord, total_aux_cols, aux_whir_vars },
            col,
        )
    }

    pub fn eval_slot(&self, slot: usize, x: Ext5, ell: usize) -> Ext5 {
        let pt = slot_pow_point(x, ell);
        let base = slot << LIBRA_SLOT_VARS;
        let mut out = Ext5::ZERO;
        for (i, limb) in self.limbs.iter().enumerate() {
            let v = poly::mle_eval_base(&limb[base..base + (1 << LIBRA_SLOT_VARS)], &pt);
            let mut basis = [Fp::ZERO; 5];
            basis[i] = Fp::ONE;
            out += v * Ext5(basis);
        }
        out
    }

    pub fn hypercube_sum(&self, slot_start: usize, rounds: usize, ell: usize) -> Ext5 {
        let scale = Ext5::from_base(Fp::TWO.pow((rounds - 1) as u64));
        (0..rounds).fold(Ext5::ZERO, |acc, i| {
            let g0 = self.eval_slot(slot_start + i, Ext5::ZERO, ell);
            let g1 = self.eval_slot(slot_start + i, Ext5::ONE, ell);
            acc + scale * (g0 + g1)
        })
    }

    pub fn prove_sumcheck(
        &self,
        slot_start: usize,
        ell: usize,
        rho: Ext5,
        mut tables: Vec<Vec<Ext5>>,
        eval_fn: impl Fn(&[Ext5]) -> Ext5 + Sync,
        aux_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
        t: &mut Transcript,
    ) -> (Vec<Ext5>, Vec<Ext5>, CoupledSumcheckProof) {
        let d_zk = (1usize << ell) - 1;
        let m = tables[0].len().trailing_zeros() as usize;
        let g01: Vec<(Ext5, Ext5)> = (0..m)
            .map(|i| {
                (
                    self.eval_slot(slot_start + i, Ext5::ZERO, ell),
                    self.eval_slot(slot_start + i, Ext5::ONE, ell),
                )
            })
            .collect();
        let k = tables.len();
        let mut point = Vec::with_capacity(m);
        let mut round_msgs = Vec::with_capacity(m);
        let mut libra_limb_evals = Vec::with_capacity(m);
        let mut prefix_g = Ext5::ZERO;

        for i in 0..m {
            let half = tables[0].len() / 2;
            let tabs = &tables;
            let mut full_evals = par::fold_range(
                half,
                1024,
                || (vec![Ext5::ZERO; d_zk + 1], vec![Ext5::ZERO; k], vec![Ext5::ZERO; k]),
                |(mut acc, mut cur, mut step), j| {
                    for (ti, tab) in tabs.iter().enumerate() {
                        cur[ti] = tab[2 * j];
                        step[ti] = tab[2 * j + 1] - tab[2 * j];
                    }
                    for x in 0..=d_zk {
                        if x != 1 {
                            acc[x] += eval_fn(&cur);
                        }
                        for ti in 0..k {
                            cur[ti] += step[ti];
                        }
                    }
                    (acc, cur, step)
                },
                |(mut a, c, s), (b, _, _)| {
                    for (x, y) in a.iter_mut().zip(b) {
                        *x += y;
                    }
                    (a, c, s)
                },
            )
            .0;

            let pow_rem = Ext5::from_base(Fp::TWO.pow((m - 1 - i) as u64));
            let suffix = if i + 1 < m {
                let ps = Ext5::from_base(Fp::TWO.pow((m - 2 - i) as u64));
                g01[i + 1..].iter().fold(Ext5::ZERO, |acc, &(a, b)| acc + ps * (a + b))
            } else {
                Ext5::ZERO
            };
            for (x, slot_ev) in full_evals.iter_mut().enumerate() {
                if x != 1 {
                    let gx = self.eval_slot(slot_start + i, Ext5::from_u64(x as u64), ell);
                    *slot_ev += rho * (pow_rem * (prefix_g + gx) + suffix);
                }
            }
            let (msg, r_i) = prover_round(t, ROUND_LABEL, &full_evals);
            for tab in &mut tables {
                *tab = poly::fold(tab, r_i);
            }
            let slot = slot_start + i;
            let gi = self.eval_slot(slot, r_i, ell);
            libra_limb_evals.push(gi);
            let pt4 = slot_pow_point(r_i, ell);
            let (sp, s_inv) = libra_combined_claim_in_aux(
                slot,
                self.slot_vars,
                &pt4,
                self.aux_col_vars,
                self.libra_col_ord,
                self.total_aux_cols,
                self.aux_whir_vars,
            );
            aux_claims.push((sp, gi * s_inv));
            prefix_g += gi;
            point.push(r_i);
            round_msgs.push(msg);
        }
        t.absorb_ext(b"dsig-rs/libra-limbs", &libra_limb_evals);
        let finals = tables.into_iter().map(|tab| tab[0]).collect();
        (point, finals, CoupledSumcheckProof { rounds: round_msgs, libra_limb_evals })
    }
}

pub fn replay_sumcheck(
    rounds: usize,
    slot_start: usize,
    slot_vars: usize,
    aux_col_vars: usize,
    libra_col_ord: usize,
    total_aux_cols: usize,
    aux_whir_vars: usize,
    ell: usize,
    initial_claim: Ext5,
    rho: Ext5,
    sc: &CoupledSumcheckProof,
    aux_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
    t: &mut Transcript,
) -> Result<(Vec<Ext5>, Ext5), RingSwitchError> {
    let d_zk = (1usize << ell) - 1;
    if sc.rounds.len() != rounds || sc.libra_limb_evals.len() != rounds {
        return Err(RingSwitchError::Shape);
    }
    let mut claim = initial_claim;
    let mut point = Vec::with_capacity(rounds);
    for msg in &sc.rounds {
        let (next_claim, r_i) =
            verifier_round(t, ROUND_LABEL, claim, msg, d_zk).ok_or(RingSwitchError::Shape)?;
        claim = next_claim;
        point.push(r_i);
    }
    t.absorb_ext(b"dsig-rs/libra-limbs", &sc.libra_limb_evals);
    let mut g_total = Ext5::ZERO;
    for (i, &r_i) in point.iter().enumerate() {
        let gi = sc.libra_limb_evals[i];
        let pt4 = slot_pow_point(r_i, ell);
        let (sp, s_inv) = libra_combined_claim_in_aux(
            slot_start + i,
            slot_vars,
            &pt4,
            aux_col_vars,
            libra_col_ord,
            total_aux_cols,
            aux_whir_vars,
        );
        aux_claims.push((sp, gi * s_inv));
        g_total += gi;
    }
    Ok((point, claim - rho * g_total))
}
