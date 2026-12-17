//! The remaining verifier query sees only Fiat–Shamir coordinates,
//! the registered child layout, its public rows and the local request.
//! No child proof, scalar verdict or claimed matrix evaluation is read.
use super::{standard_fft as fft, standard_unified::Slots};
use crate::{
    bshout::BinExtShoutObligation,
    fft_gkr::Radix4FftGkrObligation,
    structured::RowBinExtRegion,
    unified::{UnifiedStepCo, UnifiedStepSpec},
};
use dsig_binfield::BinExt as E;
use dsig_slab::{Layout, SegId};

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
        v.extend((0..if s.rho.len() == 27 { 10 } else { 12 }).map(|i| fft::R_COEFFS_WORD / 8 + i));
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

    pub fn pin(
        &self,
        layout: &Layout,
        main: SegId,
        words: &[u64],
        spec: &mut UnifiedStepSpec,
    ) -> Vec<E> {
        let range = layout.word_range(main);
        let row = &words[range.clone()];
        self.slots
            .iter()
            .map(|&i| {
                let pos = range.start + 8 * i;
                spec.dynamic_positions.extend(pos..pos + 5);
                RowBinExtRegion::read_slot(row, 0, i, 0)
            })
            .collect()
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn evaluate(
        &self,
        layout: &Layout,
        spec: &UnifiedStepSpec,
        digest: [u8; 50],
        pins: &[u64],
        coords: &[E],
    ) -> Result<[E; 2], String> {
        self.with_link(layout, spec, digest, pins, coords, None)
    }

    pub fn with_link(
        &self,
        layout: &Layout,
        spec: &UnifiedStepSpec,
        digest: [u8; 50],
        pins: &[u64],
        coords: &[E],
        link: Option<E>,
    ) -> Result<[E; 2], String> {
        self.evaluate_at(layout, spec, digest, pins, coords, link, None)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn evaluate_at(
        &self,
        layout: &Layout,
        spec: &UnifiedStepSpec,
        digest: [u8; 50],
        pins: &[u64],
        coords: &[E],
        link: Option<E>,
        lifted: Option<crate::unified::Powers>,
    ) -> Result<[E; 2], String> {
        if self.len() != coords.len()
            || !matches!(layout.bit_vars(), 27 | 29)
            || if lifted.is_some() {
                !pins.is_empty() || layout.bit_vars() != 27
            } else {
                pins.len() != spec.dynamic_positions.len()
            }
            || spec.ring_frob.is_some()
            || spec.transcript.is_none()
            || spec.squeeze.is_none()
        {
            return Err("unsupported projected key".into());
        }
        let compact = layout.bit_vars() == 27;
        if compact == spec.bshout.is_some() {
            return Err("wrong lookup schedule".into());
        }
        let fg = spec.fft_gkr.as_ref().ok_or("missing FFT")?;
        if fg.final_vars != (if compact { 10 } else { 12 }) {
            return Err("wrong child polynomial size".into());
        }
        let mut at = 0usize;
        let mut overflow = false;
        let mut draw = |n: usize| {
            let old = at;
            at += n;
            match coords.get(old..at) {
                Some(c) => c.to_vec(),
                None => {
                    overflow = true;
                    vec![E::ZERO; n]
                }
            }
        };
        let outer = draw(spec.max_outer_vars());
        let bs_ob = spec.bshout.as_ref().map(|bs| BinExtShoutObligation {
            tau_i: draw(bs.log_n),
            r_k: draw(bs.log_k),
            r_i: draw(bs.log_n),
            z_m: draw(bs.digit_vars()),
            z_i: draw(bs.log_n),
            gamma_ind: draw(1)[0],
            read: E::ZERO,
            t_val: E::ZERO,
            ind_target: E::ZERO,
        });
        let fft_ob = Radix4FftGkrObligation {
            r0: draw(fg.d_final()),
            r_batch: draw(fg.batch_vars),
            r_coeffs: draw(fg.final_vars),
            cw_val: E::ZERO,
            coeffs_val: E::ZERO,
        };
        let rho = draw(layout.bit_vars());
        let co = UnifiedStepCo {
            spec,
            vk_digest: digest,
            dynamic_values: pins,
            prior_claims: &[],
        };
        let (correction, weight) = co
            .linear_query(
                layout,
                None,
                4,
                outer,
                bs_ob,
                None,
                Some(fft_ob),
                link,
                lifted,
                &mut draw,
            )
            .map_err(|e| format!("{e:?}"))?;
        if overflow || at != coords.len() {
            return Err("inconsistent public query schedule".into());
        }
        Ok([correction, weight(&rho)])
    }
}
