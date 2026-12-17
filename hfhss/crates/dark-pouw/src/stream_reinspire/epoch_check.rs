// SPDX-License-Identifier: AGPL-3.0-or-later
//! Buyer-side precomputation of all shifted probe contributions for an epoch.
//!
//! The coefficient of `X^(td)` in `sum_j C_j(X^-1) K_j(X) mod (X^n+1)`
//! is exactly `sum_j <c0_j, X^(-td) K_j>`. Wrapping across coefficient zero
//! contributes with a minus sign. Here d = d_feat, K is the session KSK,
//! and C is one private probe's row-zero adjoint. Rows and probes are still
//! checked separately. No worker-provided values enter this precomputation.

use super::*;

/// One transform of the public key-switch upload per session. Drop after
/// creating the layer tables. Nothing in this object is sent to the worker.
pub struct BsgsCheckKey<'a> {
    pub(super) session: &'a BsgsSubringSession,
    ntt: Arc<ntt_q_simd::NttQTables>,
    reversed: Vec<ntt_q_simd::ShoupPoly>,
}

/// Private probe corrections for one immutable verifier record and one
/// session. Storage is `probes * t_slots` residues. Never export this table.
pub struct BsgsCheckTable<'a> {
    session: &'a BsgsSubringSession,
    record: &'a BsgsSketchRecord,
    pub(super) tags: Zeroizing<Vec<u64>>,
}

impl<'a> BsgsCheckKey<'a> {
    pub fn new(session: &'a BsgsSubringSession) -> Result<Self, StreamReject> {
        let cfg = session.config();
        if !session.ksk().is_canonical(cfg) {
            return Err(StreamReject::Shape);
        }
        let ntt = ntt_q_simd::NttQTables::for_degree(cfg.n);
        let reversed = session
            .ksk()
            .polys()
            .map(|poly| {
                let mut key = poly.to_vec();
                ntt_q_simd::forward_bitrev(&mut key, &ntt);
                // Inversion sends evaluation point i to n-1-i. That permutation
                // commutes with bit reversal because it complements every bit.
                key.reverse();
                ntt_q_simd::ShoupPoly::from_canonical(&key)
            })
            .collect();
        Ok(Self {
            session,
            ntt,
            reversed,
        })
    }

    /// Use a trusted buyer-generated or independently authenticated record,
    /// exactly as for BsgsEpochClient. The correction depends only on its
    /// private sketch and the session upload. No decryption reads occur.
    pub fn table(&self, record: &'a BsgsSketchRecord) -> Result<BsgsCheckTable<'a>, StreamReject> {
        let lp = &record.layer;
        let sketch = &record.sketch;
        let cfg = self.session.config();
        if *cfg != lp.config
            || lp.seed != self.session.crs
            || lp.check_ranges().is_err()
            || !sketch.matches(lp)
            || sketch.probes() < BSGS_MIN_SKETCH_TAU
        {
            return Err(StreamReject::Shape);
        }
        let g = sketch
            .probes_inner
            .read()
            .unwrap_or_else(|e| e.into_inner());
        if sketch.is_retired() {
            return Err(StreamReject::Direct);
        }
        let tau = sketch.probes();
        let mut tags = Zeroizing::new(vec![0; tau * cfg.t_slots()]);
        let mut tmp = Zeroizing::new(vec![0; cfg.n]);
        let mut sum = Zeroizing::new(vec![0; cfg.n]);
        for (pt, probe) in g.c0.iter().enumerate() {
            sum.fill(0);
            for (c, key) in probe.iter().zip(&self.reversed) {
                tmp.copy_from_slice(c);
                ntt_q_simd::forward_bitrev(&mut tmp, &self.ntt);
                ntt_q_simd::pointwise_mul_shoup_acc_lazy(&mut sum, &tmp, &key.w, &key.ws62);
            }
            // Accumulated C(X) K(X^-1) in [0, 2q). Reverse once to obtain
            // C(X^-1) K(X) and reduce before the scaled inverse.
            sum.reverse();
            for v in sum.iter_mut() {
                *v = red_q(*v);
            }
            ntt_q_simd::inverse_bitrev_scaled(&mut sum, &self.ntt);
            for t in 0..cfg.t_slots() {
                tags[t * tau + pt] = sum[t * cfg.d_feat];
            }
        }
        Ok(BsgsCheckTable {
            session: self.session,
            record,
            tags,
        })
    }
}

impl BsgsCheckTable<'_> {
    /// Same acceptance equation as BsgsSubringSketch::verify_slice. Check
    /// without reading decryption material, including on warm caches.
    pub fn check(
        &mut self,
        p: &BsgsSubringPending,
        r: &BsgsSubringResponse,
    ) -> Result<(), StreamReject> {
        let lp = &self.record.layer;
        self.session.check_reply_shape(p, lp, r)?;
        let sketch = &self.record.sketch;
        let tau = sketch.probes();
        let diff = {
            let g = sketch
                .probes_inner
                .read()
                .unwrap_or_else(|e| e.into_inner());
            if sketch.is_retired() {
                self.tags.zeroize();
                return Err(StreamReject::Direct);
            }
            let mut diff = 0;
            for dr in 0..p.active_rows {
                let y = &r.b_star[dr * lp.n_cols..(dr + 1) * lp.n_cols];
                let x = &p.b_packed[dr * lp.k..(dr + 1) * lp.k];
                let first = (p.row_offset + dr) * tau;
                for pt in 0..tau {
                    let lhs = dot_q(&g.rho[pt], y);
                    let rhs = addq(dot_q_signed(&g.u[pt], x), self.tags[first + pt]);
                    diff |= lhs ^ rhs;
                }
            }
            diff
        };
        if std::hint::black_box(diff) != 0 {
            sketch.retire_and_zeroize();
            self.tags.zeroize();
            return Err(StreamReject::Direct);
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bsgs_epoch_corrections_match_each_rotation_and_retire() {
        for cfg in [
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let seed = [9; 32];
            let entropy = SeedSource::FixedForBenchmark(&[55; 32]);
            let w = IntWeight::from_integers(
                33,
                35,
                (0..33 * 35).map(|i| ((i % 17) as i8) - 8).collect(),
            )
            .unwrap();
            let (srv, mask, sketch) =
                BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &seed, 77, &w, &entropy)
                    .unwrap();
            let session = BsgsSubringSession::new(&cfg, &seed, &entropy).unwrap();
            let record = BsgsSketchRecord::new(srv.public, mask, sketch).unwrap();
            let mut table = BsgsCheckKey::new(&session).unwrap().table(&record).unwrap();
            let slots = cfg.t_slots();
            {
                let g = record.sketch.probes_inner.read().unwrap();
                for t in 0..slots {
                    for pt in 0..3 {
                        let want = g.c0[pt]
                            .iter()
                            .zip(session.ksk().polys())
                            .fold(0, |a, (c, k)| {
                                addq(a, dot_q_subring_shift_inv(c, k, cfg.d_feat, t))
                            });
                        assert_eq!(table.tags[3 * t + pt], want);
                    }
                }
            }
            let pre = srv.prestage_ksk(session.ksk()).unwrap();
            let (q, p) = session
                .query_slice_i16(&srv.public, &vec![511; 2 * w.k], slots - 2, 2)
                .unwrap();
            let mut r = srv.respond_slice(&w, &q, &pre).unwrap();
            table.check(&p, &r).unwrap();
            r.row_offset = 0;
            assert_eq!(table.check(&p, &r), Err(StreamReject::Shape));
            assert!(!record.sketch.is_retired());
            r.row_offset = slots - 2;
            r.b_star[0] = addq(r.b_star[0], 1);
            r.b_star[w.n] = subq(r.b_star[w.n], 1);
            assert_eq!(table.check(&p, &r), Err(StreamReject::Direct));
            assert!(record.sketch.is_retired());
            assert_eq!(session.sk_reads(), 0);
        }
    }
}
