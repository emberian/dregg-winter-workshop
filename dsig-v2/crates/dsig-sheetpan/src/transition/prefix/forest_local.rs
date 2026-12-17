//! A forest slice stops after the unified prefix. It has two lookup
//! priors, no local Keccak prior, and no inner transcript of its own.
//! All slices later use the same low 27 coordinates of the joint claim.
use super::super::{
    lookup::put,
    standard_bs::{Gates, at, frob},
    standard_fft as fft,
    standard_unified::Slots,
};
use super::*;
use crate::fft_gkr::Radix4FftGkrObligation;
use crate::structured::{RowBinExtLin as L, RowBinExtRegion as Region};
use crate::unified::UnifiedStepSpec;
use dsig_binfield::BinExt as E;
use dsig_slab::SegId;
const RHO: usize = 64;
const CORRECTION: usize = 96;
const REMAINDER: usize = 97;
const TARGET: usize = 98;
const WEIGHT: usize = 99;
const SCRATCH: usize = 6000;

pub(super) struct Local {
    pub seg: SegId,
    pub slots: Slots,
}

impl Local {
    /// The only native linear query has zero proof-dependent finals.
    /// Challenge coordinates and its two responses are receiver pins.
    pub(super) fn finish(
        self,
        layout: &Layout,
        words: &mut [u64],
        spec: &mut UnifiedStepSpec,
        public: &mut Vec<u64>,
        (key, pins): View<'_>,
        digest: [u8; 50],
        ports: &forest_input::Ports,
        i: usize,
        supplied: Option<&[E]>,
        queries: &mut Vec<Vec<E>>,
    ) -> Result<[E; 2], String> {
        let s = self.slots;
        let main = self.seg;
        let c = &key.spec;
        fft::finish(
            layout,
            main,
            &s,
            c.fft_gkr.as_ref().ok_or(BAD)?,
            words,
            spec,
        )?;
        let w = &mut words[layout.word_range(main)];
        let base = layout.word_range(main).start;
        let count = s.r_outer.len() + s.fft_r0.len() + 10 + (s.sq_zeta + 1 - s.alpha_in);
        if supplied.is_some_and(|v| v.len() != count) {
            return Err("forest query length".into());
        }
        let mut queried = Vec::with_capacity(count);
        let mut pin = |slot: usize| {
            let at = slot * 8;
            spec.dynamic_positions.extend(base + at..base + at + 5);
            let x = supplied.map_or_else(|| Region::read_slot(w, 0, slot, 0), |v| v[queried.len()]);
            queried.push(x);
            public.extend(x.0.map(|limb| limb.0));
            x
        };
        let outer = s.r_outer.iter().copied().map(&mut pin).collect();
        let fft_ob = Radix4FftGkrObligation {
            r0: s.fft_r0.iter().copied().map(&mut pin).collect(),
            r_coeffs: (0..10).map(|j| pin(fft::R_COEFFS_WORD / 8 + j)).collect(),
            cw_val: E::ZERO,
            coeffs_val: E::ZERO,
        };
        let mut draws = (s.alpha_in..=s.sq_zeta).map(pin);
        let co = UnifiedStepCo {
            spec: c,
            vk_digest: digest,
            dynamic_values: pins,
            prior_claims: &[],
        };
        let (correction, weight) = co
            .linear_query(
                &key.layout,
                None,
                2,
                outer,
                None,
                None,
                Some(fft_ob),
                None,
                None,
                &mut |n| draws.by_ref().take(n).collect(),
            )
            .map_err(reason)?;
        if draws.next().is_some() {
            return Err(BAD.into());
        }
        queries.push(queried);
        let rho = &ports.point[..WIDTH];
        let rest = weight(rho);
        for (slot, value) in [(CORRECTION, correction), (REMAINDER, rest)] {
            put(w, slot, value);
            spec.dynamic_positions
                .extend(base + 8 * slot..base + 8 * slot + 5);
            public.extend_from_slice(&w[8 * slot..8 * slot + 5]);
        }
        for (j, &x) in rho.iter().enumerate() {
            put(w, RHO + j, x);
            super::super::link(
                spec,
                ports.seg,
                ports.point_word + 64 * j,
                main,
                8 * (RHO + j),
                5,
            );
        }
        let mut g = Gates::new(main, w, SCRATCH);
        let n = s.r_outer.len();
        let eq = g.eq(&s.tau_outer, &s.r_outer);
        let mut suffix = vec![L::constant(E::ONE); n + 1];
        for j in (0..n).rev() {
            suffix[j] = g.mul(suffix[j + 1].clone(), at(s.r_outer[j]).with_const(E::ONE));
        }
        let sizes = c
            .word_regions
            .iter()
            .map(|r| r.outer_vars())
            .chain(c.binext_regions.iter().map(|r| r.outer_vars()))
            .collect::<Vec<_>>();
        let mut sum = L::zero();
        for (triple, size) in s
            .word_finals
            .iter()
            .chain(&s.be_finals)
            .zip(sizes)
            .collect::<Vec<_>>()
            .into_iter()
            .rev()
        {
            let [a, b, d] = triple.map(at);
            let mut residual = g.fma(a, b, d);
            if size < n {
                residual = g.mul(residual, suffix[size].clone());
            }
            sum = g.fma(sum, at(s.alpha_outer), residual);
        }
        g.row.push_mul(0, 1, eq, sum, at(s.outer_final));
        let alpha = at(s.alpha_in);
        let mut acc = g.fma(
            alpha.clone(),
            at(fft::COEFFS_WORD / 8),
            at(fft::CW_WORD / 8),
        );
        acc = g.mul(alpha.clone(), acc); // link power
        for (triples, gamma) in [
            (&s.be_finals, at(s.gamma_be)),
            (&s.word_finals, at(s.gamma_w)),
        ] {
            for &[a, b, d] in triples.iter().rev() {
                let x = g.fma(gamma.clone(), at(d), at(b));
                let y = g.fma(gamma.clone(), x, at(a));
                acc = g.fma(alpha.clone(), acc, y);
            }
        }
        let prior = g.fma(alpha.clone(), at(32 + WIDTH), at(WIDTH));
        g.assign(
            TARGET,
            frob(s.alpha_in, 1),
            acc,
            prior.xor_with(&at(CORRECTION)),
        );
        let low: Vec<_> = (RHO..RHO + WIDTH).collect();
        let first = g.eq(&(0..WIDTH).collect::<Vec<_>>(), &low);
        let second = g.eq(&(32..32 + WIDTH).collect::<Vec<_>>(), &low);
        g.assign(WEIGHT, alpha, second, first.xor_with(&at(REMAINDER)));
        if g.next > fft::CW_WORD / 8 {
            return Err("forest arithmetic overflow".into());
        }
        spec.binext_regions.push(g.row);
        for (slot, offset) in [(TARGET, ports.target_word), (WEIGHT, ports.weight_word)] {
            super::super::link(spec, main, 8 * slot, ports.seg, offset + 8 * i, 5);
        }
        Ok([TARGET, WEIGHT].map(|s| Region::read_slot(w, 0, s, 0)))
    }
}
