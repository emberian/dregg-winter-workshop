// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single-use, buyer-local windows of a BSGS layer. The buyer first checks
//! the worker's prepared correction against the private adjoint (no request
//! and no decryption). Only then can it compute v*A_pub and discard A_pub.
//! Retain just the designated product slots, secret probes and small tags.
//! Each encrypted reply must still pass its own check before phase use.
use super::*;

/// A public correction slice in row-major order for one local session.
/// The caller, not the worker, chooses the slot range and key.
pub struct BsgsWindowPlan<'p, 's> {
    pub key: &'p BsgsCheckKey<'s>,
    pub first: usize,
    pub rows: usize,
    pub correction: &'p [u64],
}

struct Row {
    input: Zeroizing<Vec<u64>>,
    phase: Zeroizing<Vec<u64>>,
    tags: Zeroizing<Vec<u64>>,
}
struct Window<'s> {
    session: &'s BsgsSubringSession,
    first: usize,
    slots: Vec<Row>,
}

/// Consume an independently authenticated record once. Provision all sessions
/// sharing its probes together. A failed check destroys this entire group.
/// Applications must also prevent reuse across restarts and account for
/// their chosen key's total sample budget. No cross-process ledger is implied.
pub struct BsgsWindowClient<'s> {
    lp: BsgsSubringLayerParams,
    probes: Option<BsgsSubringProbes>,
    windows: Vec<Window<'s>>,
    pending: Option<(usize, BsgsSubringPending)>,
}

impl<'s> BsgsWindowClient<'s> {
    pub fn prepare(
        mut record: BsgsSketchRecord,
        plans: &[BsgsWindowPlan<'_, 's>],
    ) -> Result<Self, StreamReject> {
        let lp = record.layer;
        let cfg = &lp.config;
        if plans.is_empty() || record.is_degenerate() || record.sketch.is_retired() {
            return Err(StreamReject::Shape);
        }
        lp.check_ranges().map_err(|_| StreamReject::Shape)?;
        epoch_client::check_mask(&lp, &record.mask)?;
        let tau = record.sketch.probes();
        let mut windows = Vec::with_capacity(plans.len());
        let mut diff = 0;
        for (index, p) in plans.iter().enumerate() {
            if p.first >= cfg.t_slots()
                || p.rows == 0
                || p.rows > cfg.t_slots() - p.first
                || p.correction.len() != p.rows * lp.n_cols
                || p.correction.iter().any(|&a| a >= Q_STREAM)
                || plans[..index]
                    .iter()
                    .any(|other| std::ptr::eq(other.key.session, p.key.session))
            {
                return Err(StreamReject::Shape);
            }
            // Setting b=0 in the check verifies M alone. No encryption is
            // generated, so none of the planned query slots are consumed.
            let table = p.key.table(&record)?;
            let g = record
                .sketch
                .probes_inner
                .read()
                .unwrap_or_else(|e| e.into_inner());
            let mut slots = Vec::with_capacity(p.rows);
            for (dr, m) in p.correction.chunks_exact(lp.n_cols).enumerate() {
                let t = (p.first + dr) * tau;
                let tags = &table.tags[t..t + tau];
                for (r, &tag) in g.rho.iter().zip(tags) {
                    diff |= dot_q(r, m) ^ tag;
                }
                slots.push(Row {
                    input: Zeroizing::new(Vec::with_capacity(lp.k)),
                    phase: Zeroizing::new(Vec::with_capacity(lp.n_cols)),
                    tags: Zeroizing::new(tags.to_vec()),
                });
            }
            windows.push(Window {
                session: p.key.session,
                first: p.first,
                slots,
            });
        }
        // All keys and all rows pass or none get a decryption-key read.
        if std::hint::black_box(diff) != 0 {
            return Err(StreamReject::Direct);
        }
        let inner = record
            .sketch
            .probes_inner
            .get_mut()
            .unwrap_or_else(|e| e.into_inner());
        // Leave c0 in the original record so that Drop zeroizes it.
        let probes = BsgsSubringProbes {
            rho: std::mem::take(&mut inner.rho),
            u: std::mem::take(&mut inner.u),
            c0: Vec::new(),
        };
        drop(record.sketch);
        let d = cfg.d_feat;
        for w in &mut windows {
            epoch_client::products(
                &w.session.s,
                lp.k_tiles,
                |i| expand_bsgs_a_block(&lp.seed, cfg, lp.layer, i),
                |b, sa| {
                    let count = d.min(lp.k - b * d);
                    for (i, row) in w.slots.iter_mut().enumerate() {
                        let start = (w.first + i) * d;
                        row.input.extend_from_slice(&sa[start..start + count]);
                    }
                },
            );
            for (i, row) in w.slots.iter_mut().enumerate() {
                let mut noise = w.session.query_noise(lp.layer, w.first + i);
                for a in row.input.iter_mut() {
                    *a = subq(*a, res_small(cbd_with_eta(&mut noise, cfg.cbd_eta())));
                }
            }
            w.session.phase_products(&record.mask, |b, phase| {
                let count = d.min(lp.n_cols - b * d);
                for (i, row) in w.slots.iter_mut().enumerate() {
                    let start = (w.first + i) * d;
                    row.phase.extend_from_slice(&phase[start..start + count]);
                }
            });
        }
        Ok(Self {
            lp,
            probes: Some(probes),
            windows,
            pending: None,
        })
    }

    pub fn layer(&self) -> &BsgsSubringLayerParams {
        &self.lp
    }
    pub fn is_retired(&self) -> bool {
        self.probes.is_none()
    }

    /// Live arithmetic payload. Excludes session keys, ledger, allocation
    /// metadata, transport and pending ciphertext copies.
    pub fn payload_bytes(&self) -> usize {
        let Some(p) = &self.probes else { return 0 };
        let probes = p.rho.len() * (self.lp.n_cols + self.lp.k);
        let rows = self
            .windows
            .iter()
            .flat_map(|w| &w.slots)
            .map(|r| r.input.len() + r.phase.len() + r.tags.len())
            .sum::<usize>();
        8 * (probes + rows)
    }

    /// Index is the position in the authenticated local plan list.
    /// Serial use per layer. The client holds the pending request internally.
    pub fn query_slice_i16(
        &mut self,
        index: usize,
        x: &[i16],
        first: usize,
        rows: usize,
    ) -> Result<BsgsSubringBatchQuery, StreamError> {
        if self.is_retired() || self.pending.is_some() {
            return Err(StreamError::Params);
        }
        let lp = &self.lp;
        let w = self.windows.get_mut(index).ok_or(StreamError::Shape)?;
        let offset = first.checked_sub(w.first).ok_or(StreamError::Shape)?;
        if rows == 0
            || offset >= w.slots.len()
            || rows > w.slots.len() - offset
            || x.len() != rows * lp.k
        {
            return Err(StreamError::Shape);
        }
        lp.check_window_i16(x)?;
        w.session.reserve_slots(lp.layer, first, rows)?;
        let mut b = vec![0i64; x.len()];
        let zero = vec![0i64; lp.k];
        for (i, r) in w.slots[offset..offset + rows].iter_mut().enumerate() {
            let slice = i * lp.k..(i + 1) * lp.k;
            i16::encrypt_slot_center(
                &r.input,
                &zero,
                &x[slice.clone()],
                lp.delta_bits,
                &mut b[slice],
            );
            // Dropping a Zeroizing allocation releases the slot immediately.
            drop(std::mem::take(&mut r.input));
        }
        self.pending = Some((
            index,
            BsgsSubringPending {
                session_id: Arc::clone(&w.session.session_id),
                layer: lp.layer,
                row_offset: first,
                active_rows: rows,
                k: lp.k,
                b_packed: b.clone(),
                context: lp.query_context(),
            },
        ));
        Ok(BsgsSubringBatchQuery {
            layer: lp.layer,
            row_offset: first,
            active_rows: rows,
            k: lp.k,
            b_packed: b,
        })
    }

    pub fn verify_and_decrypt(
        &mut self,
        resp: &BsgsSubringResponse,
    ) -> Result<Vec<i64>, StreamReject> {
        let (index, p) = self.pending.take().ok_or(StreamReject::Shape)?;
        let lp = &self.lp;
        let w = &mut self.windows[index];
        let result = w.session.check_reply_shape(&p, lp, resp).and_then(|_| {
            let g = self.probes.as_ref().ok_or(StreamReject::Direct)?;
            let offset = p.row_offset - w.first;
            let slots = &mut w.slots[offset..offset + p.active_rows];
            let mut diff = 0;
            for (dr, row) in slots.iter().enumerate() {
                let b = &p.b_packed[dr * lp.k..(dr + 1) * lp.k];
                let y = &resp.b_star[dr * lp.n_cols..(dr + 1) * lp.n_cols];
                for pt in 0..g.rho.len() {
                    diff |= dot_q(&g.rho[pt], y) ^ addq(dot_q_signed(&g.u[pt], b), row.tags[pt]);
                }
            }
            if std::hint::black_box(diff) != 0 {
                return Err(StreamReject::Direct);
            }
            let mut out = vec![0; resp.b_star.len()];
            for (i, r) in slots.iter_mut().enumerate() {
                let start = i * lp.n_cols;
                ntt_q_simd::decrypt_round_shift(
                    &r.phase,
                    &resp.b_star[start..start + lp.n_cols],
                    lp.delta_bits,
                    &mut out[start..start + lp.n_cols],
                );
                drop(std::mem::take(&mut r.phase));
                drop(std::mem::take(&mut r.tags));
            }
            Ok(out)
        });
        if result.is_err() {
            self.probes = None;
            self.windows.clear();
        }
        result
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    fn fixture(cfg: BsgsSubringConfig) -> (IntWeight, BsgsSubringServerLayer, BsgsPublicMask) {
        let weights = (0..37 * 43).map(|i| (i * 13 % 35) as i8 - 17).collect();
        let w = IntWeight::from_integers(37, 43, weights).unwrap();
        let (server, mask) = BsgsSubringServerLayer::setup(&cfg, &[31; 32], 7, &w).unwrap();
        (w, server, mask)
    }
    fn session(cfg: &BsgsSubringConfig, b: u8) -> BsgsSubringSession {
        BsgsSubringSession::new(cfg, &[31; 32], &SeedSource::FixedForBenchmark(&[b; 32])).unwrap()
    }
    fn select(bank: &BsgsPrestagedMasks, t: usize, count: usize) -> Vec<u64> {
        let mut m = Vec::new();
        for slot in t..t + count {
            for j in 0..bank.n_cols {
                m.push(bank.m_blocks[j / bank.d_feat][slot * bank.d_feat + j % bank.d_feat]);
            }
        }
        m
    }
    fn record(
        w: &IntWeight,
        s: &BsgsSubringServerLayer,
        mask: &BsgsPublicMask,
    ) -> BsgsSketchRecord {
        let sk = s.build_sketch(w, &SeedSource::OsEntropy, 3).unwrap();
        BsgsSketchRecord::new(s.public, mask.clone(), sk).unwrap()
    }
    #[test]
    fn exact_ciphertext_and_output_across_windows() {
        for cfg in [
            BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap(),
            BsgsSubringConfig::everyday80(),
            BsgsSubringConfig::standard128(),
        ] {
            let (w, s, mask) = fixture(cfg);
            let original = session(&cfg, 1);
            // Only an equivalence test: both clients encrypt identical inputs
            // with identical coins, no distinct plaintext ever reuses a mask.
            let parallel = session(&cfg, 1);
            let b = s.prestage_ksk(original.ksk()).unwrap();
            let key = BsgsCheckKey::new(&parallel).unwrap();
            let start = cfg.t_slots() - 4;
            let plan = BsgsWindowPlan {
                key: &key,
                first: start,
                rows: 4,
                correction: &select(&b, start, 4),
            };
            let mut c = BsgsWindowClient::prepare(record(&w, &s, &mask), &[plan]).unwrap();
            assert_eq!(parallel.sk_reads(), 1);
            let r = record(&w, &s, &mask);
            let mut full = BsgsEpochClient::new(&original, &r).unwrap();
            full.stage_inputs(start + 1).unwrap();
            assert_eq!(
                c.query_slice_i16(0, &[1; 37], start - 1, 1).err(),
                Some(StreamError::Shape)
            );
            let mut live = c.payload_bytes();
            for (t, count) in [(start, 3), (start + 3, 1)] {
                let x: Vec<_> = (0..count * w.k)
                    .map(|j| if j % 2 == 0 { 511i16 } else { -511 })
                    .collect();
                let q = c.query_slice_i16(0, &x, t, count).unwrap();
                assert!(c.query_slice_i16(0, &x, t, count).is_err());
                let (other, p) = full.query_slice_i16(&x, t, count).unwrap();
                assert_eq!(q.b_packed, other.b_packed);
                let a = s.respond_slice(&w, &q, &b).unwrap();
                let y = c.verify_and_decrypt(&a).unwrap();
                assert_eq!(y, full.verify_and_decrypt_slice(p, &a).unwrap());
                for (row, out) in x.chunks_exact(w.k).zip(y.chunks_exact(w.n)) {
                    for (j, &v) in out.iter().enumerate() {
                        let dot: i64 = row
                            .iter()
                            .enumerate()
                            .map(|(k, &x)| x as i64 * w.w[k * w.n + j] as i64)
                            .sum();
                        assert_eq!(dot, v);
                    }
                }
                live -= 8 * count * (w.k + w.n + 3);
                assert_eq!(c.payload_bytes(), live);
                assert!(c.verify_and_decrypt(&a).is_err());
                assert_eq!(
                    parallel.query_slice_i16(&s.public, &x, t, count).err(),
                    Some(StreamError::SecretReuse)
                );
            }
            assert_eq!(parallel.sk_reads(), 1);
            assert_eq!(live, 8 * 3 * (w.n + w.k));
        }
    }
    #[test]
    fn preflight_and_group_retirement() {
        let cfg = BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap();
        let (w, s, mask) = fixture(cfg);
        for case in 0..5 {
            let a = session(&cfg, 2 + 2 * case);
            let b = session(&cfg, 3 + 2 * case);
            let ka = BsgsCheckKey::new(&a).unwrap();
            let kb = BsgsCheckKey::new(&b).unwrap();
            let ma = s.prestage_ksk(a.ksk()).unwrap();
            let mb = s.prestage_ksk(b.ksk()).unwrap();
            let mut bank = select(&mb, 4, 2);
            if case == 0 {
                bank[w.n] = addq(bank[w.n], 1);
            }
            let plans = [
                BsgsWindowPlan {
                    key: &ka,
                    first: 2,
                    rows: 2,
                    correction: &select(&ma, 2, 2),
                },
                BsgsWindowPlan {
                    key: if case == 1 { &ka } else { &kb },
                    first: 4,
                    rows: 2,
                    correction: &bank,
                },
            ];
            let c = BsgsWindowClient::prepare(record(&w, &s, &mask), &plans);
            if case <= 1 {
                assert_eq!(
                    c.err(),
                    Some(if case == 0 {
                        StreamReject::Direct
                    } else {
                        StreamReject::Shape
                    })
                );
                assert_eq!((a.sk_reads(), b.sk_reads()), (0, 0));
                continue;
            }
            let mut c = c.unwrap();
            // Consumption through the uncached path rules out a later
            // overlapping request, but does not burn an adjacent free slot.
            let _ = a.query_slice_i16(&s.public, &[1; 37], 3, 1).unwrap();
            assert_eq!(
                c.query_slice_i16(0, &[1; 74], 2, 2).err(),
                Some(StreamError::SecretReuse)
            );
            let q = c.query_slice_i16(0, &[1; 37], 2, 1).unwrap();
            let mut r = s
                .respond_slice(&w, &q, if case == 2 { &mb } else { &ma })
                .unwrap();
            if case == 3 {
                r.b_star.pop();
            }
            if case == 4 {
                r.b_star[0] = addq(r.b_star[0], 1);
            }
            assert_eq!(
                c.verify_and_decrypt(&r).err(),
                Some(if case == 3 {
                    StreamReject::Shape
                } else {
                    StreamReject::Direct
                })
            );
            assert!(c.is_retired());
            assert_eq!(c.payload_bytes(), 0);
            assert!(c.query_slice_i16(1, &[1; 37], 4, 1).is_err());
            assert_eq!((a.sk_reads(), b.sk_reads()), (1, 1));
        }
    }
    #[test]
    fn registered_blocks_require_expected_model_and_mask() {
        let (w, s, mask) = fixture(BsgsSubringConfig::insecure_test(64, 4, 2, 2).unwrap());
        let (t, m) =
            BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, s.blocks().to_vec())
                .unwrap();
        assert_eq!(s.public, t.public);
        assert_eq!(m, mask);
        let mut wrong = s.blocks().to_vec();
        wrong[0].a_pub[0] = addq(wrong[0].a_pub[0], 1);
        assert!(BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, wrong).is_err());
        assert!(BsgsSubringServerLayer::from_trusted_blocks(&s.public, &w, vec![]).is_err());
        let mut other = s.public;
        other.layer += 1;
        assert!(
            BsgsSubringServerLayer::from_trusted_blocks(&other, &w, s.blocks().to_vec()).is_err()
        );
    }
}
