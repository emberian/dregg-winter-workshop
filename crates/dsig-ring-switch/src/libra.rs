//! Committed `Libra` univariate-sum sumcheck masking packed directly into `aux_whir`.

use std::sync::OnceLock;

use dsig_field::rng::XofRng;
use dsig_field::{Ext5, Fp, Transcript, par, poly};
use dsig_whir::{stack_columns, stacked_point};

use crate::params::{CoupledSumcheckProof, LIBRA_SLOT_VARS, RingSwitchError};

fn barycentric_weights(n: usize) -> &'static [Fp] {
    static W4: OnceLock<[Fp; 4]> = OnceLock::new();
    static W16: OnceLock<[Fp; 16]> = OnceLock::new();
    let compute = |len: usize| -> Vec<Fp> {
        (0..len)
            .map(|i| {
                let mut den = Fp::ONE;
                for j in 0..len {
                    if i != j {
                        den *= Fp::new(i as u64) - Fp::new(j as u64);
                    }
                }
                den.inverse()
            })
            .collect()
    };
    match n {
        4 => W4.get_or_init(|| compute(4).try_into().unwrap()),
        16 => W16.get_or_init(|| compute(16).try_into().unwrap()),
        _ => panic!("unsupported barycentric size"),
    }
}

/// Zero-inversion `O(n)` Lagrange evaluation on `0..n` using precomputed `Fp` barycentric weights.
pub fn barycentric_at(evals: &[Ext5], r: Ext5) -> Ext5 {
    let n = evals.len();
    let w = barycentric_weights(n);
    let mut pref = [Ext5::ONE; 16];
    for i in 1..n {
        pref[i] = pref[i - 1] * (r - Fp::new((i - 1) as u64));
    }
    let mut suff = Ext5::ONE;
    let mut total = Ext5::ZERO;
    for i in (0..n).rev() {
        total += (evals[i] * w[i]) * (pref[i] * suff);
        suff *= r - Fp::new(i as u64);
    }
    total
}

pub fn pad_point(mut pt: Vec<Ext5>, target_vars: usize) -> Vec<Ext5> {
    pt.resize(target_vars, Ext5::ZERO);
    pt
}

fn power_point_4(x: Ext5, ell: usize) -> [Ext5; LIBRA_SLOT_VARS] {
    let mut p = [Ext5::ZERO; LIBRA_SLOT_VARS];
    let mut cur = x;
    for slot in p.iter_mut().take(ell) {
        *slot = cur;
        cur = cur.square();
    }
    p
}

fn combine_limbs(lv: &[Ext5; 5]) -> Ext5 {
    let mut out = Ext5::ZERO;
    for (i, &v) in lv.iter().enumerate() {
        let mut basis = [Fp::ZERO; 5];
        basis[i] = Fp::ONE;
        out += v * Ext5(basis);
    }
    out
}

fn libra_claim_in_aux(
    limb: usize,
    slot: usize,
    slot_vars: usize,
    pt4: &[Ext5; LIBRA_SLOT_VARS],
    aux_col_vars: usize,
    libra_col_ord: usize,
    total_aux_cols: usize,
    aux_whir_vars: usize,
) -> Vec<Ext5> {
    let mut row_pt = pt4.to_vec();
    for b in 0..slot_vars {
        row_pt.push(Ext5::from_u64(((slot >> b) & 1) as u64));
    }
    let in_libra = pad_point(stacked_point(limb, 5, &row_pt), aux_col_vars);
    pad_point(stacked_point(libra_col_ord, total_aux_cols, &in_libra), aux_whir_vars)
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
        let pt = power_point_4(x, ell);
        let base = slot << LIBRA_SLOT_VARS;
        let lv: [Ext5; 5] = core::array::from_fn(|l| {
            poly::mle_eval_base(&self.limbs[l][base..base + (1 << LIBRA_SLOT_VARS)], &pt)
        });
        combine_limbs(&lv)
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
        let mut libra_limb_evals = Vec::with_capacity(5 * m);
        let mut prefix_g = Ext5::ZERO;

        for i in 0..m {
            let half = tables[0].len() / 2;
            let tabs = &tables;
            let f_evals = par::fold_range(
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
            let mut msg = Vec::with_capacity(d_zk);
            for x in 0..=d_zk {
                if x != 1 {
                    let gx = self.eval_slot(slot_start + i, Ext5::from_u64(x as u64), ell);
                    msg.push(f_evals[x] + rho * (pow_rem * (prefix_g + gx) + suffix));
                }
            }
            t.absorb_ext(b"dsig-rs/sc-round", &msg);
            let r_i = t.challenge_ext();
            for tab in &mut tables {
                *tab = poly::fold(tab, r_i);
            }
            let slot = slot_start + i;
            let pt4 = power_point_4(r_i, ell);
            let base = slot << LIBRA_SLOT_VARS;
            let mut lv = [Ext5::ZERO; 5];
            for limb in 0..5 {
                let v = poly::mle_eval_base(&self.limbs[limb][base..base + (1 << LIBRA_SLOT_VARS)], &pt4);
                lv[limb] = v;
                libra_limb_evals.push(v);
                let sp = libra_claim_in_aux(
                    limb,
                    slot,
                    self.slot_vars,
                    &pt4,
                    self.aux_col_vars,
                    self.libra_col_ord,
                    self.total_aux_cols,
                    self.aux_whir_vars,
                );
                aux_claims.push((sp, v));
            }
            prefix_g += combine_limbs(&lv);
            point.push(r_i);
            round_msgs.push(msg);
        }
        t.absorb_ext(b"dsig-rs/libra-limbs", &libra_limb_evals);
        let finals = tables.into_iter().map(|tab| tab[0]).collect();
        (point, finals, CoupledSumcheckProof { rounds: round_msgs, libra_limb_evals })
    }
}

#[allow(clippy::too_many_arguments)]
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
    if sc.rounds.len() != rounds || sc.libra_limb_evals.len() != 5 * rounds {
        return Err(RingSwitchError::Shape);
    }
    let mut claim = initial_claim;
    let mut point = Vec::with_capacity(rounds);
    for msg in &sc.rounds {
        if msg.len() != d_zk {
            return Err(RingSwitchError::Shape);
        }
        t.absorb_ext(b"dsig-rs/sc-round", msg);
        let mut evals = Vec::with_capacity(d_zk + 1);
        evals.push(msg[0]);
        evals.push(claim - msg[0]);
        evals.extend_from_slice(&msg[1..]);
        let r_i = t.challenge_ext();
        claim = barycentric_at(&evals, r_i);
        point.push(r_i);
    }
    t.absorb_ext(b"dsig-rs/libra-limbs", &sc.libra_limb_evals);
    let mut g_total = Ext5::ZERO;
    for (i, &r_i) in point.iter().enumerate() {
        let slot = slot_start + i;
        let pt4 = power_point_4(r_i, ell);
        let mut lv = [Ext5::ZERO; 5];
        for limb in 0..5 {
            let v = sc.libra_limb_evals[5 * i + limb];
            lv[limb] = v;
            let sp = libra_claim_in_aux(
                limb,
                slot,
                slot_vars,
                &pt4,
                aux_col_vars,
                libra_col_ord,
                total_aux_cols,
                aux_whir_vars,
            );
            aux_claims.push((sp, v));
        }
        g_total += combine_limbs(&lv);
    }
    Ok((point, claim - rho * g_total))
}
