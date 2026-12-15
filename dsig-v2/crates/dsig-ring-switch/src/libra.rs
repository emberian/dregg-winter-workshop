//! Committed `Libra` univariate-sum sumcheck masking packed into `aux_whir` and verified via
//! [`dsig_field::sumcheck`] + Kronecker basis projection.

use dsig_field::libra::{self, LibraRounds, LimbMaskBank, limb_mask_opening_point};
use dsig_field::rng::XofRng;
use dsig_field::sumcheck::{bind, multivariate_message, verifier_round};
use dsig_field::{Ext5, Fp, WordChannel, ext5::dot_base, poly};
use dsig_whir::{stack_columns, stacked_point};

use crate::params::{CoupledSumcheckProof, RingSwitchError};

const ROUND_LABEL: &[u8] = b"dsig-rs/sc-round";

pub fn pad_point(mut pt: Vec<Ext5>, target_vars: usize) -> Vec<Ext5> {
    pt.resize(target_vars, Ext5::ZERO);
    pt
}

/// The `aux_whir` claim that opens `g_slot(r_i)`: the bank's [`limb_mask_opening_point`]
/// placed in the Libra column of the stacked aux commitment, and its value `g_slot(r_i) * c`.
fn libra_claim_in_aux(
    slot: usize,
    slot_vars: usize,
    r_i: Ext5,
    ell: usize,
    g_ri: Ext5,
    aux_col_vars: usize,
    libra_col_ord: usize,
    total_aux_cols: usize,
    aux_whir_vars: usize,
) -> (Vec<Ext5>, Ext5) {
    let (in_bank, c) = limb_mask_opening_point(slot_vars, slot, r_i, ell);
    let in_col = pad_point(in_bank, aux_col_vars);
    (pad_point(stacked_point(libra_col_ord, total_aux_cols, &in_col), aux_whir_vars), g_ri * c)
}

/// The Libra masks of the coupled sumchecks, packed as one column of `aux_whir`.
pub struct LibraMaskBank {
    bank: LimbMaskBank,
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
        let bank = LimbMaskBank::sample(total_rounds, rng);
        let slices: Vec<&[Fp]> = bank.limbs.iter().map(|c| c.as_slice()).collect();
        let mut col = stack_columns(&slices);
        assert!(col.len() <= (1usize << aux_col_vars));
        col.resize(1usize << aux_col_vars, Fp::ZERO);
        (Self { bank, aux_col_vars, libra_col_ord, total_aux_cols, aux_whir_vars }, col)
    }

    /// `S_G` of the `rounds` width-`ell` masks from `slot_start`.
    pub fn hypercube_sum(&self, slot_start: usize, rounds: usize, ell: usize) -> Ext5 {
        libra::mask_sum(&self.bank.view(slot_start, rounds, ell))
    }

    /// Both gates are multiplied by the selector 1-z, with z bound last.
    /// Store only the z=0 tables, ordered as selector, public weights, witness.
    /// The z=1 public weights repeat and its witness columns are the committed
    /// random halves. They enter only in the final round, where we evaluate
    /// their MLEs at the challenges already drawn.
    pub fn prove_sumcheck<T: WordChannel>(
        &self,
        slot_start: usize,
        ell: usize,
        rho: Ext5,
        mut tables: Vec<Vec<Ext5>>,
        blind_halves: &[&[Fp]],
        eval_fn: impl Fn(&[Ext5]) -> Ext5 + Sync,
        aux_claims: &mut Vec<(Vec<Ext5>, Ext5)>,
        t: &mut T,
    ) -> (Vec<Ext5>, Vec<Ext5>, CoupledSumcheckProof) {
        let d_zk = (1usize << ell) - 1;
        let m = tables[0].len().trailing_zeros() as usize + 1;
        let witness_start = tables.len() - blind_halves.len();
        let mask = self.bank.view(slot_start, m, ell);
        let mut libra = LibraRounds::new(&mask);
        let mut point = Vec::with_capacity(m);
        let mut round_msgs = Vec::with_capacity(m);
        let mut libra_limb_evals = Vec::with_capacity(m);

        for i in 0..m {
            if i + 1 == m {
                let weights = poly::eq_table(&point);
                for (j, tab) in tables.iter_mut().enumerate() {
                    let blind = if j == 0 {
                        Ext5::ZERO
                    } else if j < witness_start {
                        tab[0]
                    } else {
                        dot_base(&weights, blind_halves[j - witness_start])
                    };
                    tab.push(blind);
                }
            }
            let mut msg = if ell == 4 && i + 1 < m {
                // On z=0 the largest gate is a degree-eight digit product
                // times a linear weight. Extend its sum to all 15 Libra nodes.
                let short = multivariate_message(&tables, 11, &eval_fn);
                extend_degree_nine(short)
            } else {
                multivariate_message(&tables, d_zk, &eval_fn)
            };
            libra.mask_message(&mask, rho, &mut msg);
            t.absorb_field(ROUND_LABEL, &msg);
            let r_i = t.challenge::<Ext5>();
            bind(&mut tables, r_i);
            let gi = libra.bind(&mask, r_i);
            libra_limb_evals.push(gi);
            aux_claims.push(libra_claim_in_aux(
                slot_start + i,
                self.bank.slot_vars,
                r_i,
                ell,
                gi,
                self.aux_col_vars,
                self.libra_col_ord,
                self.total_aux_cols,
                self.aux_whir_vars,
            ));
            point.push(r_i);
            round_msgs.push(msg);
        }
        t.absorb_field(b"dsig-rs/libra-limbs", &libra_limb_evals);
        let finals = tables.into_iter().map(|tab| tab[0]).collect();
        (point, finals, CoupledSumcheckProof { rounds: round_msgs, libra_limb_evals })
    }
}

/// The wire skips node 1. Nodes 2 through 11 form a consecutive stencil
/// for a degree-nine polynomial over Ext5. Advance the last differences
/// four times to recover nodes 12 through 15 before adding the full mask.
fn extend_degree_nine(mut msg: Vec<Ext5>) -> Vec<Ext5> {
    let mut diff: [Ext5; 10] = msg[1..].try_into().expect("ten consecutive samples");
    for level in 1..10 {
        for j in 0..10 - level {
            diff[j] = diff[j + 1] - diff[j];
        }
    }
    for _ in 12..=15 {
        for j in 1..10 {
            diff[j] = diff[j] + diff[j - 1];
        }
        msg.push(diff[9]);
    }
    msg
}

pub fn replay_sumcheck<T: WordChannel>(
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
    t: &mut T,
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
    t.absorb_field(b"dsig-rs/libra-limbs", &sc.libra_limb_evals);
    for (i, (&r_i, &gi)) in point.iter().zip(&sc.libra_limb_evals).enumerate() {
        aux_claims.push(libra_claim_in_aux(
            slot_start + i,
            slot_vars,
            r_i,
            ell,
            gi,
            aux_col_vars,
            libra_col_ord,
            total_aux_cols,
            aux_whir_vars,
        ));
    }
    Ok((point, libra::unmask(claim, rho, &sc.libra_limb_evals)))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::prover::eval_stage2_point;
    use crate::tables::digit_product;
    use dsig_field::Transcript;

    #[test]
    fn selector_rounds_equal_dense_libra() {
        let mut rng = XofRng::from_seed([43; 32]);
        let rows = 32;
        let rounds = 6;
        let (bank, _) = LibraMaskBank::sample_packed_column(rounds, 12, 7, 8, 15, &mut rng);
        let rho = rng.ext5();
        let gammas: [_; 7] = core::array::from_fn(|_| rng.ext5());
        for x in gammas {
            for radix in [2, 4, 8] {
                let expected = (0..radix).fold(Ext5::ONE, |a, c| a * (x - Fp::new(c as u64)));
                assert_eq!(digit_product(x, radix), expected);
            }
        }
        let gate = |u: &[Ext5]| eval_stage2_point(u, 3, 4, 8, &gammas);
        let mut live = vec![vec![Ext5::ONE; rows]];
        for _ in 1..11 {
            live.push((0..rows).map(|_| rng.ext5()).collect());
        }
        let blinds: Vec<Vec<_>> = (0..5).map(|_| (0..rows).map(|_| rng.fp()).collect()).collect();
        let mut dense = live.clone();
        dense[0].resize(2 * rows, Ext5::ZERO);
        for tab in &mut dense[1..6] {
            tab.extend_from_within(..);
        }
        for (tab, blind) in dense[6..].iter_mut().zip(&blinds) {
            tab.extend(blind.iter().copied().map(Ext5::from_base));
        }
        let refs: Vec<_> = blinds.iter().map(Vec::as_slice).collect();
        let (point, finals, sc) = bank.prove_sumcheck(
            0, 4, rho, live, &refs, gate, &mut Vec::new(), &mut Transcript::new(b"dense"),
        );
        let mask = bank.bank.view(0, rounds, 4);
        let mut libra = LibraRounds::new(&mask);
        let mut t = Transcript::new(b"dense");
        for i in 0..rounds {
            let mut msg = multivariate_message(&dense, 15, &gate);
            libra.mask_message(&mask, rho, &mut msg);
            assert_eq!(sc.rounds[i], msg);
            t.absorb_field(ROUND_LABEL, &msg);
            let r = t.challenge_ext();
            assert_eq!(point[i], r);
            assert_eq!(sc.libra_limb_evals[i], libra.bind(&mask, r));
            bind(&mut dense, r);
        }
        assert_eq!(finals, dense.iter().map(|tab| tab[0]).collect::<Vec<_>>());
    }
}
