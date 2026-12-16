// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Buyer-local BSGS epoch products. One ring product contains all T slots.
//! A cache borrows a single session and an immutable verifier record.
//! These products are as private as the corresponding keys. Never export them.

use super::*;

/// Opt-in space/time trade for repeated calls. Storage beyond the record is
/// `n * (k_tiles + out_blocks)` u64s once both products have been computed.
/// Supply a locally generated or independently authenticated record. Format
/// validation alone does not authenticate a worker-supplied sketch.
pub struct BsgsEpochClient<'a> {
    session: &'a BsgsSubringSession,
    record: &'a BsgsSketchRecord,
    inputs: Zeroizing<Vec<u64>>,
    ready_rows: usize,
    phases: Option<Zeroizing<Vec<u64>>>,
    checks: Option<BsgsCheckTable<'a>>,
}

impl<'a> BsgsEpochClient<'a> {
    pub fn new(
        session: &'a BsgsSubringSession,
        record: &'a BsgsSketchRecord,
    ) -> Result<Self, StreamReject> {
        let lp = &record.layer;
        if lp.config != session.config
            || lp.seed != session.crs
            || lp.check_ranges().is_err()
            || !record.sketch.matches(lp)
            || record.sketch.is_retired()
        {
            return Err(StreamReject::Shape);
        }
        check_mask(lp, &record.mask)?;
        let mut inputs = Zeroizing::new(Vec::with_capacity(lp.k_tiles * lp.config.n));
        products(
            &session.s,
            lp.k_tiles,
            |b| expand_bsgs_a_block(&lp.seed, &lp.config, lp.layer, b),
            |_, p| inputs.extend_from_slice(p),
        );
        Ok(Self {
            session,
            record,
            inputs,
            ready_rows: 0,
            phases: None,
            checks: None,
        })
    }

    /// Fold fresh slot-specific noise into s*A for a prefix of the epoch.
    /// The query subtracts (s*A - e) in those slots. This produces exactly
    /// the same ciphertext as adding e while encrypting. Remaining slots
    /// still generate noise on demand, including a batch crossing the prefix.
    /// Extending the prefix neither burns nor reopens any slots.
    pub fn stage_inputs(&mut self, rows: usize) -> Result<(), StreamError> {
        let lp = &self.record.layer;
        if rows > lp.t_slots() || self.record.sketch.is_retired() {
            return Err(StreamError::Params);
        }
        let cfg = &lp.config;
        let d = cfg.d_feat;
        for t in self.ready_rows..rows {
            let mut noise = self.session.query_noise(lp.layer, t);
            for (b, poly) in self.inputs.chunks_exact_mut(cfg.n).enumerate() {
                let rem = d.min(lp.k - b * d);
                for m in &mut poly[t * d..t * d + rem] {
                    *m = subq(*m, res_small(cbd_with_eta(&mut noise, cfg.cbd_eta())));
                }
            }
            self.ready_rows = t + 1;
        }
        Ok(())
    }

    /// Optional precomputation for long epochs. The original check is used
    /// until this succeeds. There is no retry with another check on failure.
    pub fn prepare_checks(&mut self, key: &BsgsCheckKey<'a>) -> Result<(), StreamReject> {
        if !std::ptr::eq(self.session, key.session) {
            return Err(StreamReject::Shape);
        }
        self.checks = Some(key.table(self.record)?);
        Ok(())
    }

    pub fn product_bytes(&self) -> usize {
        (self.inputs.len() + self.phases.as_ref().map_or(0, |v| v.len())) * 8
    }

    /// Uses the session's slot ledger, including slots used via the uncached API.
    pub fn query_slice_i16(
        &self,
        x: &[i16],
        row_offset: usize,
        active_rows: usize,
    ) -> Result<(BsgsSubringBatchQuery, BsgsSubringPending), StreamError> {
        if self.record.sketch.is_retired() {
            return Err(StreamError::Params);
        }
        self.record.layer.check_window_i16(x)?;
        self.session.query_slice_inner(
            &self.record.layer,
            x,
            row_offset,
            active_rows,
            Some((&self.inputs, self.ready_rows)),
        )
    }

    /// Fill v * A_pub only after the first successful check. Later responses
    /// must independently pass the same check before reading cached phases.
    pub fn verify_and_decrypt_slice(
        &mut self,
        pending: BsgsSubringPending,
        resp: &BsgsSubringResponse,
    ) -> Result<Vec<i64>, StreamReject> {
        let lp = &self.record.layer;
        let verified = match &mut self.checks {
            Some(table) => table.check(&pending, resp),
            None => self
                .session
                .check_reply(&pending, lp, resp, &self.record.sketch),
        };
        if let Err(e) = verified {
            if self.record.sketch.is_retired() {
                self.phases = None;
                self.inputs.zeroize();
            }
            return Err(e);
        }
        let phases = self.phases.get_or_insert_with(|| {
            let mut values = Zeroizing::new(Vec::with_capacity(lp.out_blocks * lp.config.n));
            self.session.phase_products(&self.record.mask, |_, phase| {
                values.extend_from_slice(phase)
            });
            values
        });
        let mut out = vec![0; resp.b_star.len()];
        for (ob, phase) in phases.chunks_exact(lp.config.n).enumerate() {
            round_block(lp, resp, ob, phase, &mut out);
        }
        Ok(out)
    }
}

pub(super) fn check_mask(
    lp: &BsgsSubringLayerParams,
    mask: &BsgsPublicMask,
) -> Result<(), StreamReject> {
    if !mask.is_canonical(lp.config.n, lp.out_blocks)
        || mask.digest(&lp.config, &lp.seed, lp.layer, &lp.w_digest) != lp.mask_digest
    {
        return Err(StreamReject::MaskPublic);
    }
    Ok(())
}

// Share arithmetic with the streaming client. It retains only one temporary polynomial.
pub(super) fn products(
    secret: &[i8],
    count: usize,
    public: impl Fn(usize) -> Vec<u64>,
    mut visit: impl FnMut(usize, &[u64]),
) {
    let ntt = NttQ::for_degree(secret.len());
    let mut hat = Zeroizing::new(
        secret
            .iter()
            .map(|&c| res_small(c as i64))
            .collect::<Vec<_>>(),
    );
    ntt.fwd(&mut hat);
    let sh = Zeroizing::new(ntt_q_simd::ShoupPoly::from_canonical(&hat));
    for b in 0..count {
        let mut poly = Zeroizing::new(public(b));
        ntt.fwd(&mut poly);
        ntt_q_simd::pointwise_mul_shoup_lazy_inplace(&mut poly, &sh.w, &sh.ws62);
        ntt.inv(&mut poly);
        visit(b, &poly);
    }
}

pub(super) fn round_block(
    lp: &BsgsSubringLayerParams,
    resp: &BsgsSubringResponse,
    ob: usize,
    phase: &[u64],
    out: &mut [i64],
) {
    let d = lp.config.d_feat;
    let c0 = ob * d;
    let rem = d.min(lp.n_cols - c0);
    for dr in 0..resp.active_rows {
        let slot = (resp.row_offset + dr) * d;
        let off = dr * lp.n_cols + c0;
        ntt_q_simd::decrypt_round_shift(
            &phase[slot..slot + rem],
            &resp.b_star[off..off + rem],
            lp.delta_bits,
            &mut out[off..off + rem],
        );
    }
}

impl Zeroize for ntt_q_simd::ShoupPoly {
    fn zeroize(&mut self) {
        ntt_q_simd::ShoupPoly::zeroize(self);
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bsgs_post_prefix_honest_then_wrong_key() {
        let cfg = BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap();
        let seed = [11; 32];
        let w = IntWeight::from_integers(32, 32, vec![1; 1024]).unwrap();
        let entropy = SeedSource::FixedForBenchmark(&[17; 32]);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &seed, 3, &w, &entropy).unwrap();
        let rec = BsgsSketchRecord::new(srv.public, mask, sketch).unwrap();
        let s = BsgsSubringSession::new(&cfg, &seed, &entropy).unwrap();
        let other = BsgsSubringSession::new(&cfg, &seed, &SeedSource::FixedForBenchmark(&[18; 32]))
            .unwrap();
        let good = srv.prestage_ksk(s.ksk()).unwrap();
        let wrong = srv.prestage_ksk(other.ksk()).unwrap();
        let mut client = BsgsEpochClient::new(&s, &rec).unwrap();
        client.stage_inputs(9).unwrap();
        client
            .prepare_checks(&BsgsCheckKey::new(&s).unwrap())
            .unwrap();
        for t in [8, 9, 10] {
            let (q, p) = client.query_slice_i16(&[1; 32], t, 1).unwrap();
            let r = srv
                .respond_slice(&w, &q, if t == 10 { &wrong } else { &good })
                .unwrap();
            let got = client.verify_and_decrypt_slice(p, &r);
            if t == 10 {
                assert_eq!(got, Err(StreamReject::Direct));
            } else {
                assert_eq!(got, Ok(vec![32; 32]));
            }
            assert_eq!(s.sk_reads(), 1);
            assert_eq!(rec.sketch.is_retired(), t == 10);
        }
    }

    #[test]
    fn bsgs_refuse_malformed_staged_data_and_mutated_descriptor() {
        let cfg = BsgsSubringConfig::insecure_test(32, 8, 4, 2).unwrap();
        let mut w = IntWeight::from_integers(32, 32, vec![1; 1024]).unwrap();
        let seed = [11; 32];
        let (mut srv, _) = BsgsSubringServerLayer::setup(&cfg, &seed, 3, &w).unwrap();
        let entropy = SeedSource::FixedForBenchmark(&[17; 32]);
        let s = BsgsSubringSession::new(&cfg, &seed, &entropy).unwrap();
        let mut pre = srv.prestage_ksk(s.ksk()).unwrap();
        let (q, _) = s.query_slice_i16(&srv.public, &[1; 32], 0, 1).unwrap();
        pre.m_blocks[0][0] = Q_STREAM;
        assert_eq!(
            srv.respond_slice(&w, &q, &pre).err(),
            Some(StreamError::Shape)
        );
        pre.m_blocks[0].clear();
        assert_eq!(
            srv.respond_slice(&w, &q, &pre).err(),
            Some(StreamError::Shape)
        );
        pre.m_blocks.clear();
        assert_eq!(
            srv.respond_slice(&w, &q, &pre).err(),
            Some(StreamError::Shape)
        );
        srv.public.layer += 1;
        assert!(srv.build_sketch(&w, &entropy, 3).is_err());
        w.w.pop();
        assert_eq!(
            BsgsSubringServerLayer::setup(&cfg, &seed, 3, &w).err(),
            Some(StreamError::Shape)
        );
    }

    #[test]
    fn bsgs_refuse_cross_session_crs_and_sketch_before_decryption() {
        let cfg = BsgsSubringConfig::insecure_test(32, 8, 4, 2).unwrap();
        let w = IntWeight::from_integers(32, 32, vec![1; 1024]).unwrap();
        let entropy = SeedSource::FixedForBenchmark(&[17; 32]);
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &[11; 32], 3, &w, &entropy)
                .unwrap();
        let rec = BsgsSketchRecord::new(srv.public, mask, sketch).unwrap();
        let make = |seed, nonce| {
            BsgsSubringSession::new(
                &cfg,
                &[seed; 32],
                &SeedSource::FixedForBenchmark(&[nonce; 32]),
            )
            .unwrap()
        };
        let (s, other, wrong) = (make(11, 1), make(11, 2), make(12, 3));
        let pre = srv.prestage_ksk(other.ksk()).unwrap();
        let (q, p) = s.query_slice_i16(&srv.public, &[1; 32], 0, 1).unwrap();
        let r = srv.respond_slice(&w, &q, &pre).unwrap();
        assert_eq!(
            other.verify_and_decrypt_slice(p, &srv.public, &r, &rec.mask, &rec.sketch),
            Err(StreamReject::Shape)
        );
        let mut cached = BsgsEpochClient::new(&other, &rec).unwrap();
        cached
            .prepare_checks(&BsgsCheckKey::new(&other).unwrap())
            .unwrap();
        let (q, p) = s.query_slice_i16(&srv.public, &[1; 32], 1, 1).unwrap();
        let r = srv.respond_slice(&w, &q, &pre).unwrap();
        assert_eq!(
            cached.verify_and_decrypt_slice(p, &r),
            Err(StreamReject::Shape)
        );
        assert_eq!(other.sk_reads(), 0);
        assert!(!rec.sketch.is_retired());
        assert_eq!(
            wrong.query_slice_i16(&srv.public, &[1; 32], 0, 1).err(),
            Some(StreamError::Shape)
        );
        assert!(wrong.used_slots.lock().unwrap().is_empty());
        assert!(BsgsEpochClient::new(&wrong, &rec).is_err());
        assert!(BsgsCheckKey::new(&wrong).unwrap().table(&rec).is_err());
        assert_eq!(wrong.sk_reads(), 0);
        let w2 = IntWeight::from_integers(32, 32, vec![-1; 1024]).unwrap();
        let (alt, m, _) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &[11; 32], 3, &w2, &entropy)
                .unwrap();
        let mixed = BsgsSketchRecord {
            layer: alt.public,
            mask: m,
            sketch: rec.sketch,
        };
        assert!(mixed.encode().is_err());
        assert!(BsgsEpochClient::new(&s, &mixed).is_err());
        assert!(srv
            .build_sketch_with_probes(&w, vec![vec![0; 32]; 3])
            .is_err());
    }

    #[test]
    fn epoch_products_match_uncached_and_retire_on_cross_row_tamper() {
        let cfg = BsgsSubringConfig::everyday80();
        let seed = [51; 32];
        let entropy = SeedSource::FixedForBenchmark(&[44; 32]);
        let (k, n) = (39, 45);
        let w = IntWeight::from_integers(k, n, (0..k * n).map(|i| (i % 17) as i8 - 8).collect())
            .unwrap();
        let (srv, mask, sketch) =
            BsgsSubringServerLayer::setup_and_build_sketch(&cfg, &seed, 77, &w, &entropy).unwrap();
        let session = || BsgsSubringSession::new(&cfg, &seed, &entropy).unwrap();
        let (s, reference) = (session(), session());
        let pre = srv.prestage_ksk(s.ksk()).unwrap();
        let lp = srv.public;
        let mut rec = BsgsSketchRecord::new(lp, mask, sketch).unwrap();
        rec.mask.a_pub[0][1] ^= 1;
        assert!(matches!(
            BsgsEpochClient::new(&s, &rec),
            Err(StreamReject::MaskPublic)
        ));
        let record = || {
            BsgsSketchRecord::new(
                lp,
                BsgsPublicMask {
                    a_pub: srv.blocks().iter().map(|b| b.a_pub.clone()).collect(),
                },
                srv.build_sketch(&w, &entropy, 3).unwrap(),
            )
            .unwrap()
        };
        let rec = record();
        let mut cache = BsgsEpochClient::new(&s, &rec).unwrap();
        assert_eq!(
            cache.query_slice_i16(&[0; 1], 9, 1).err(),
            Some(StreamError::Shape)
        );
        let (other, _) = s.query_slice_i16(&lp, &vec![7; k], 9, 1).unwrap();
        assert_eq!(
            cache.query_slice_i16(&vec![7; k], 9, 1).err(),
            Some(StreamError::SecretReuse)
        );
        assert_eq!(cache.product_bytes(), 2 * cfg.n * 8);
        assert!(cache.stage_inputs(65).is_err());
        cache.stage_inputs(2).unwrap();
        cache.stage_inputs(1).unwrap();
        assert_eq!(
            cache.prepare_checks(&BsgsCheckKey::new(&reference).unwrap()),
            Err(StreamReject::Shape)
        );
        cache
            .prepare_checks(&BsgsCheckKey::new(&s).unwrap())
            .unwrap();
        let (q, p) = cache.query_slice_i16(&vec![7; k], 4, 1).unwrap();
        assert_ne!(q.b_packed, other.b_packed);
        let mut r = srv.respond_slice(&w, &q, &pre).unwrap();
        r.row_offset += 1;
        assert_eq!(
            cache.verify_and_decrypt_slice(p, &r),
            Err(StreamReject::Shape)
        );
        assert_eq!(s.sk_reads(), 0);
        assert_eq!(
            s.query_slice_i16(&lp, &vec![7; k], 4, 1).err(),
            Some(StreamError::SecretReuse)
        );
        for (start, rows) in [(0, 3), (7, 1), (62, 2)] {
            if start == 62 {
                cache.stage_inputs(64).unwrap();
            }
            let x: Vec<i16> = (0..k * rows).map(|i| (i % 1023) as i16 - 511).collect();
            let (q, p) = cache.query_slice_i16(&x, start, rows).unwrap();
            let (qr, pr) = reference.query_slice_i16(&lp, &x, start, rows).unwrap();
            assert_eq!(q, qr);
            let r = srv.respond_slice(&w, &q, &pre).unwrap();
            let oracle: Vec<i64> = x
                .chunks_exact(k)
                .flat_map(|row| {
                    (0..n)
                        .map(|j| {
                            row.iter()
                                .enumerate()
                                .map(|(i, &a)| a as i64 * w.w[i * n + j] as i64)
                                .sum::<i64>()
                        })
                        .collect::<Vec<_>>()
                })
                .collect();
            let want = reference
                .verify_and_decrypt_slice(pr, &lp, &r, &cache.record.mask, &cache.record.sketch)
                .unwrap();
            assert_eq!(oracle, want);
            assert_eq!(cache.verify_and_decrypt_slice(p, &r).unwrap(), want);
            assert_eq!(s.sk_reads(), 1);
            assert_eq!(cache.product_bytes(), 4 * cfg.n * 8);
        }
        std::thread::scope(|scope| {
            let reserve = || cache.query_slice_i16(&vec![511; k], 13, 1).is_ok();
            let contender = scope.spawn(reserve);
            assert_ne!(reserve(), contender.join().unwrap());
        });
        let (honest, waiting) = cache.query_slice_i16(&vec![7; k], 11, 1).unwrap();
        let honest = srv.respond_slice(&w, &honest, &pre).unwrap();
        let (q, p) = cache.query_slice_i16(&vec![1; 2 * k], 30, 2).unwrap();
        let mut r = srv.respond_slice(&w, &q, &pre).unwrap();
        r.b_star[0] = addq(r.b_star[0], 1);
        r.b_star[n] = subq(r.b_star[n], 1);
        assert_eq!(
            cache.verify_and_decrypt_slice(p, &r),
            Err(StreamReject::Direct)
        );
        assert!(cache.record.sketch.is_retired());
        assert!(cache.phases.is_none());
        assert!(cache.query_slice_i16(&vec![0; k], 12, 1).is_err());
        assert_eq!(
            cache.verify_and_decrypt_slice(waiting, &honest),
            Err(StreamReject::Direct)
        );
        assert_eq!(s.sk_reads(), 1);
        let cold = session();
        let cold_record = record();
        let mut fresh = BsgsEpochClient::new(&cold, &cold_record).unwrap();
        let (_, p) = fresh.query_slice_i16(&vec![1; 2 * k], 30, 2).unwrap();
        assert_eq!(
            fresh.verify_and_decrypt_slice(p, &r),
            Err(StreamReject::Direct)
        );
        assert_eq!(cold.sk_reads(), 0);
        assert!(fresh.phases.is_none());
    }
}
