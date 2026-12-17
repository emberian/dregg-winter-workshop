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

    pub fn link_width(&self) -> usize {
        self.link_coordinates.len()
    }

    pub fn len(&self) -> usize {
        self.slots.len()
    }

    pub fn link_point(&self, coords: &[E]) -> Result<Vec<E>, String> {
        if coords.len() != self.len() {
            return Err("wrong link coordinate count".into());
        }
        Ok(self.link_coordinates.iter().map(|&i| coords[i]).collect())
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

#[cfg(test)]
mod tests {
    use super::*;
    use crate::structured::LinkRangeRule;
    use crate::transition::join::{prefix::matrix::Plan, wrap::opening::empty};
    use dsig_binfield::{BinTranscript, poly::eq_table};

    #[test]
    fn singleton_and_mixed_matrices_preserve_order() {
        let layout = Layout::new(&[("left", 10), ("right", 10)]).unwrap();
        let second = Layout::new(&[("other", 10), ("further", 10)]).unwrap();
        let mut a = empty();
        a.link_ranges.push(LinkRangeRule {
            src_seg: layout.id("left").unwrap(),
            src_word_base: 0,
            src_stride_log: 0,
            dst_seg: layout.id("right").unwrap(),
            dst_word_base: 2,
            dst_stride_log: 1,
            count: 3,
            word_pairs: vec![(0, 0), (1, 1)],
        });
        let mut b = a.clone();
        b.dynamic_positions.push(4);
        assert_ne!(a.spec_digest(), b.spec_digest());
        let mut c = b.clone();
        c.link_ranges[0].dst_word_base = 3;
        // Single row, two pairs, three lanes, padded word address bits.
        let n = 1 + 1 + 2 + layout.bit_vars() - 6;
        let order: Vec<_> = (0..n).collect();
        let q = Query {
            slots: order.clone(),
            link_coordinates: order,
        };
        let mut cut = q.clone();
        cut.link_coordinates.pop();
        assert!(Plan::new([(&layout, &a, &cut)].into_iter()).is_err());
        let mut tx = BinTranscript::new(b"matrix-order-test");
        let points = tx.challenge_exts(3 * n);
        let singleton = Plan::new([(&layout, &a, &q)].into_iter()).unwrap();
        let advice = singleton.issue(b"s", b"p", &points[..n]).unwrap();
        assert!(advice.is_empty());
        let got = singleton.decide(b"s", b"p", &points[..n], &[]).unwrap();
        assert_eq!(
            got[0],
            a.link_weight(
                &layout,
                &eq_table(&[]),
                &points[2..4],
                &points[1..2],
                points[0],
                &points[4..n]
            )
        );
        assert!(singleton.decide(b"s", b"p", &points[..n], &[0]).is_err());
        // Two different specs with identical static links share a
        // group. The other matrix of the same width must stay separate.
        let plan = Plan::new([(&layout, &a, &q), (&layout, &c, &q), (&second, &b, &q)].into_iter())
            .unwrap();
        let mut groups = plan.summary();
        groups.sort_unstable();
        assert_eq!(groups, vec![(n, 1), (n, 2)]);
        let packet = plan.issue(b"s", b"p", &points).unwrap();
        assert_eq!(packet.len(), plan.bytes());
        let verified = plan.decide(b"s", b"p", &points, &packet).unwrap();
        for ((layout, s), (point, value)) in [(&layout, &a), (&layout, &c), (&second, &b)]
            .into_iter()
            .zip(points.chunks_exact(n).zip(verified))
        {
            assert_eq!(
                value,
                s.link_weight(
                    layout,
                    &eq_table(&[]),
                    &point[2..4],
                    &point[1..2],
                    point[0],
                    &point[4..]
                )
            );
        }
        assert!(plan.decide(b"other", b"p", &points, &packet).is_err());
        assert!(plan.decide(b"s", b"other", &points, &packet).is_err());
        assert!(
            plan.decide(b"s", b"p", &points[..3 * n - 1], &packet)
                .is_err()
        );
        assert!(plan.decide(b"s", b"p", &points, &packet[1..]).is_err());
    }
}
