//! The remaining verifier query sees only Fiat–Shamir coordinates,
//! the registered child layout, its public rows and the local request.
//! No child proof, scalar verdict or claimed matrix evaluation is read.
use super::{standard_fft as fft, standard_unified::Slots};

/// Slot order is fixed by the registration. Preserve repeated reads.
#[derive(Clone, PartialEq, Eq)]
pub(super) struct Query {
    pub(super) slots: Vec<usize>,
    link_coordinates: Vec<usize>,
}

impl Query {
    pub fn new(s: &Slots) -> Self {
        let mut v = vec![];
        v.extend(&s.r_outer);
        v.extend(&s.bs_tau_i);
        v.extend(&s.bs_r_k);
        v.extend(&s.bs_r_i);
        v.extend(&s.bs_zp);
        if !s.bs_tau_i.is_empty() {
            v.push(s.bs_gamma_ind);
        }
        v.extend(&s.fft_r0);
        v.extend(&s.fft_batch);
        v.extend((0..if s.rho.len() == 29 { 12 } else { 10 }).map(|i| fft::R_COEFFS_WORD / 8 + i));
        v.extend(&s.rho);
        // Remaining challenges in UnifiedStepCo::linear_query order.
        v.extend([s.alpha_in, s.gamma_w, s.gamma_be]);
        for span in [
            &s.tail_bit,
            &s.tail_slot,
            &s.tail_lane,
            &s.tau_b,
            &s.tau_r,
            &s.tau_l,
            &s.tau_p,
        ] {
            v.extend(span);
        }
        v.extend([s.beta_t, s.beta_f, s.tr_zeta, s.tr_eta, s.sq_zeta]);
        // The same registered slots determine both the public pin order
        // and the coordinates of the static incidence polynomial.
        let link_coordinates = std::iter::once(&s.beta_t)
            .chain(&s.tau_p)
            .chain(&s.tau_l)
            .chain(&s.tau_r)
            .chain(&s.rho[6..])
            .map(|slot| {
                v.iter()
                    .position(|x| x == slot)
                    .expect("missing link coordinate")
            })
            .collect();
        Self {
            slots: v,
            link_coordinates,
        }
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

}
