// SPDX-License-Identifier: AGPL-3.0-or-later
//! An enrolled Everyday80 PTQ1_0 trunk for the native Bonsai engine.
//!
//! Register the immutable engine weights once against trusted public descriptors.
//! For each job send only the fresh public uploads to the worker. Select one
//! session and contiguous range per projection, then stream the corresponding
//! buyer-authenticated v2 records and worker corrections into `prepare`.
//! The online callback receives only a session number and an encrypted query.
//!
//! The session budget and slot ledger are process-local. The caller must own
//! enrollment, checkpoint identity, authenticated storage and durable retirement
//! of consumed verifier records (including abandoned or rejected jobs). Never
//! accept private probes from a worker. A callback is a transport boundary,
//! without isolation, receipts or payment semantics of its own.
//!
//! `Hfhss.Phase32.recoverColumn` covers the final signed integer under the
//! checked phase congruence and strict noise bound. The tail model and sketch
//! soundness are separate. All compact admission, probe checks, key reads,
//! slot reservations and rounding stay inside dark-pouw.

use super::{
    engine_err, quantize_activations_absmax, BonsaiGgufModel, BonsaiProjStats,
    BonsaiProjectionBackend, BonsaiPtq1Weight, BonsaiRunConfig, BonsaiWeightQuant, InferenceError,
    SecurityTier,
};
use dark_pouw::stream_reinspire::{
    BsgsCheckKey, BsgsSketchRecord, BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload,
    BsgsSubringLayerParams, BsgsSubringResponse, BsgsSubringSession, BsgsWindowClient,
    BsgsWindowPlan, BSGS_CERTIFIED_LIFETIME_CELLS,
};
use dark_pouw::xof::SeedSource;
use std::collections::{HashMap, HashSet};
use std::time::Instant;

const ACT_BITS: u8 = 10;
const MAX_INPUT: u16 = (1 << (ACT_BITS - 1)) - 1;
const SAMPLE_CAP: u64 = 1 << 24;

// The descriptor caps k and n at 2^24 and Everyday80 has 64 slots.
fn charge(
    samples: &mut u64,
    cells: &mut u64,
    rows: usize,
    k: usize,
    n: usize,
) -> Result<(), InferenceError> {
    let next_samples = *samples + rows as u64 * k as u64;
    let next_cells = *cells + rows as u64 * n as u64;
    if next_samples > SAMPLE_CAP || next_cells > BSGS_CERTIFIED_LIFETIME_CELLS {
        return Err(engine_err("compact BSGS key or phase budget exceeded"));
    }
    *samples = next_samples;
    *cells = next_cells;
    Ok(())
}

/// Reusable public metadata. Borrowing the immutable model prevents a same-name
/// replacement and avoids rehashing the entire GGUF at every decode position.
pub struct RegisteredProjection<'m> {
    weight: &'m BonsaiPtq1Weight,
    descriptor: BsgsSubringLayerParams,
    scales: Vec<f32>,
}

impl<'m> RegisteredProjection<'m> {
    /// Recompute the integer weight digest, column bounds and profile locally
    /// at enrollment. The temporary integer matrix is released immediately.
    pub fn register(
        weight: &'m BonsaiPtq1Weight,
        descriptor: BsgsSubringLayerParams,
    ) -> Result<Self, InferenceError> {
        if weight.quant != BonsaiWeightQuant::Ptq1_0
            || weight.k != descriptor.k
            || weight.n != descriptor.n_cols
            || descriptor.config != BsgsSubringConfig::everyday80()
        {
            return Err(engine_err("compact BSGS weight or profile mismatch"));
        }
        descriptor.check_ranges()?;
        let iw = weight.to_col_max_norm7_int_weight()?;
        let expected = BsgsSubringLayerParams::derive(
            &descriptor.config,
            &descriptor.seed,
            descriptor.layer,
            &iw,
            descriptor.mask_digest,
        )?;
        if expected != descriptor {
            return Err(engine_err("compact BSGS registration disagrees with model"));
        }
        Ok(Self {
            weight,
            descriptor,
            scales: iw.col_scale,
        })
    }

    pub fn layer(&self) -> u64 {
        self.descriptor.layer
    }

    pub fn name(&self) -> &str {
        &self.weight.name
    }
}

/// A buyer-chosen assignment. The correction supplied at preparation must
/// contain exactly these rows, in row-major output order.
#[derive(Clone, Copy)]
pub struct ProjectionWindow<'m> {
    pub projection: &'m RegisteredProjection<'m>,
    pub session: usize,
    pub first: usize,
    pub rows: usize,
}

/// Fresh keys are never imported, exported or shared with other query paths.
/// Only the public uploads leave this owner. One preparation spends the group.
pub struct CompactSessions {
    keys: Vec<BsgsSubringSession>,
    max_rows: usize,
    crs: [u8; 32],
    spent: bool,
    setup_ms: f64,
}

impl CompactSessions {
    pub fn new(cfg: &BonsaiRunConfig, count: usize) -> Result<Self, InferenceError> {
        cfg.validate()?;
        if count == 0
            || cfg.security != SecurityTier::Everyday80
            || cfg.stream_params_override.is_some()
            || cfg.act_bits != ACT_BITS
            || cfg.stream_lm_head
            || cfg.packed_batch_rows > 1
        {
            return Err(engine_err(
                "compact BSGS requires Everyday80, 10-bit absmax and a local head",
            ));
        }
        let start = Instant::now();
        let params = BsgsSubringConfig::everyday80();
        let keys = (0..count)
            .map(|_| BsgsSubringSession::new(&params, &cfg.crs_seed, &SeedSource::OsEntropy))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(Self {
            keys,
            max_rows: cfg.max_session_rows,
            crs: cfg.crs_seed,
            spent: false,
            setup_ms: start.elapsed().as_secs_f64() * 1e3,
        })
    }

    pub fn uploads(&self) -> impl ExactSizeIterator<Item = &BsgsSubringKskUpload> {
        self.keys.iter().map(BsgsSubringSession::ksk)
    }

    /// Include every KSK polynomial and every planned input coefficient.
    /// Check the phase union bound across the entire job before loading secrets.
    pub fn samples(&self, plan: &[ProjectionWindow<'_>]) -> Result<Vec<u64>, InferenceError> {
        if self.spent || plan.is_empty() {
            return Err(engine_err("spent or empty compact BSGS epoch"));
        }
        let cfg = BsgsSubringConfig::everyday80();
        let mut samples = vec![(cfg.num_ksk_polys() * cfg.n) as u64; self.keys.len()];
        let mut cells = 0u64;
        let mut layers = HashSet::new();
        let mut names = HashSet::new();
        for p in plan {
            let lp = &p.projection.descriptor;
            if lp.seed != self.crs
                || p.session >= samples.len()
                || p.rows == 0
                || p.rows > self.max_rows
                || p.first >= cfg.t_slots()
                || p.rows > cfg.t_slots() - p.first
                || !layers.insert(lp.layer)
                || !names.insert(p.projection.name())
            {
                return Err(engine_err("invalid or duplicate compact BSGS window"));
            }
            charge(&mut samples[p.session], &mut cells, p.rows, lp.k, lp.n_cols)?;
        }
        Ok(samples)
    }
}

struct Active<'s, 'm> {
    projection: &'m RegisteredProjection<'m>,
    session: usize,
    next: usize,
    end: usize,
    client: BsgsWindowClient<'s>,
}

/// A fixed-window backend. No automatic rollover or plaintext fallback.
/// Probe and phase payloads are discarded on a failed exchange.
pub struct CompactEpoch<'s, 'm, F> {
    active: HashMap<&'m str, Active<'s, 'm>>,
    respond: F,
    stats: BonsaiProjStats,
}

impl<'s, 'm, F> CompactEpoch<'s, 'm, F>
where
    F: FnMut(usize, &BsgsSubringBatchQuery) -> Result<BsgsSubringResponse, InferenceError>,
{
    /// Require complete ordered coverage of the actual trunk before use.
    pub fn for_trunk(
        model: &'m BonsaiGgufModel,
        sessions: &'s mut CompactSessions,
        plan: &[ProjectionWindow<'m>],
        load: impl FnMut(&ProjectionWindow<'m>) -> Result<(BsgsSketchRecord, Vec<u64>), InferenceError>,
        respond: F,
    ) -> Result<Self, InferenceError> {
        let weights = model.trunk_only_weights();
        if weights.len() != plan.len()
            || weights
                .iter()
                .zip(plan)
                .any(|(&w, p)| !std::ptr::eq(w, p.projection.weight))
        {
            return Err(engine_err(
                "compact BSGS plan does not cover the ordered trunk",
            ));
        }
        Self::prepare(sessions, plan, load, respond)
    }

    /// Prepare a registered set of projections. The buyer-local loader should
    /// authenticate and durably claim one record before returning it. Its
    /// correction may come from the worker and is checked by prepare_compact.
    pub fn prepare(
        sessions: &'s mut CompactSessions,
        plan: &[ProjectionWindow<'m>],
        mut load: impl FnMut(
            &ProjectionWindow<'m>,
        ) -> Result<(BsgsSketchRecord, Vec<u64>), InferenceError>,
        respond: F,
    ) -> Result<Self, InferenceError> {
        let start = Instant::now();
        sessions.samples(plan)?;
        sessions.spent = true;
        let keys = sessions
            .keys
            .iter()
            .map(BsgsCheckKey::new)
            .collect::<Result<Vec<_>, _>>()
            .map_err(InferenceError::StreamRejected)?;
        let mut active = HashMap::new();
        for p in plan {
            let (record, correction) = load(p)?;
            if record.layer != p.projection.descriptor {
                return Err(engine_err("wrong compact BSGS verifier record"));
            }
            let window = BsgsWindowPlan {
                key: &keys[p.session],
                first: p.first,
                rows: p.rows,
                correction: &correction,
            };
            let client = BsgsWindowClient::prepare_compact(record, &[window], MAX_INPUT)
                .map_err(InferenceError::StreamRejected)?;
            active.insert(
                p.projection.name(),
                Active {
                    projection: p.projection,
                    session: p.session,
                    next: p.first,
                    end: p.first + p.rows,
                    client,
                },
            );
        }
        let stats = BonsaiProjStats {
            setup_ms: sessions.setup_ms,
            prestage_ms: start.elapsed().as_secs_f64() * 1e3,
            ksk_upload_bytes: sessions
                .keys
                .iter()
                .map(|s| s.ksk().wire_bytes(s.config()))
                .sum(),
            sk_reads: sessions.keys.iter().map(BsgsSubringSession::sk_reads).sum(),
            ..BonsaiProjStats::default()
        };
        Ok(Self {
            active,
            respond,
            stats,
        })
    }

    /// Only live window arithmetic. Excludes public scales, keys, model and transport.
    pub fn payload_bytes(&self) -> usize {
        self.active.values().map(|a| a.client.payload_bytes()).sum()
    }
}

impl<F> BonsaiProjectionBackend for CompactEpoch<'_, '_, F>
where
    F: FnMut(usize, &BsgsSubringBatchQuery) -> Result<BsgsSubringResponse, InferenceError>,
{
    fn prepare_weight(&mut self, w: &BonsaiPtq1Weight) -> Result<(), InferenceError> {
        if !self
            .active
            .get(w.name.as_str())
            .is_some_and(|a| std::ptr::eq(a.projection.weight, w))
        {
            return Err(engine_err(
                "unregistered compact BSGS tensor or retired epoch",
            ));
        }
        Ok(())
    }

    fn begin_step(&mut self, rows: usize) -> Result<(), InferenceError> {
        if rows == 0
            || self.active.is_empty()
            || self.active.values().any(|a| rows > a.end - a.next)
        {
            return Err(engine_err("compact BSGS step exceeds remaining windows"));
        }
        Ok(())
    }

    fn project_rotated(
        &mut self,
        w: &BonsaiPtq1Weight,
        x: &[f32],
        rows: usize,
    ) -> Result<Vec<f32>, InferenceError> {
        self.prepare_weight(w)?;
        let start = Instant::now();
        let a = self
            .active
            .get_mut(w.name.as_str())
            .expect("checked registration");
        if rows == 0 || rows > a.end - a.next {
            return Err(engine_err("compact BSGS projection outside window"));
        }
        let qa = quantize_activations_absmax(x, rows, w.k, ACT_BITS)?;
        let q = a.client.query_slice_i16(0, &qa.data, a.next, rows)?;
        a.next += rows;
        self.stats.stream_queries += 1;
        self.stats.query_bytes += q.wire_bytes();
        let result = (self.respond)(a.session, &q).and_then(|response| {
            self.stats.response_bytes += response.wire_bytes();
            a.client
                .verify_and_decrypt(&response)
                .map_err(InferenceError::StreamRejected)
        });
        let y = match result {
            Ok(y) => y,
            Err(err) => {
                self.stats.rejected_queries += 1;
                self.active.clear();
                return Err(err);
            }
        };
        let mut out = Vec::with_capacity(y.len());
        for (row, &scale) in y.chunks_exact(w.n).zip(&qa.act_scales) {
            out.extend(
                row.iter()
                    .zip(&a.projection.scales)
                    .map(|(&v, &s)| (v as f64 * f64::from(scale) * f64::from(s)) as f32),
            );
        }
        self.stats.projections += 1;
        self.stats.total_limbs += 1;
        self.stats.infer_ms += start.elapsed().as_secs_f64() * 1e3;
        Ok(out)
    }

    fn stats(&self) -> BonsaiProjStats {
        self.stats
    }
}

#[cfg(test)]
mod tests {
    use super::super::{fixtures::synth_ptq1_weight, ScaleQuantMode};
    use super::*;
    use dark_pouw::stream_reinspire::{
        BsgsPrestagedMasks, BsgsSubringServerLayer, StreamReject, BSGS_SKETCH_TAU, Q_STREAM,
    };

    fn select(m: &BsgsPrestagedMasks, p: &ProjectionWindow<'_>) -> Vec<u64> {
        let mut v = Vec::new();
        for t in p.first..p.first + p.rows {
            for j in 0..m.n_cols {
                v.push(m.m_blocks[j / m.d_feat][t * m.d_feat + j % m.d_feat]);
            }
        }
        v
    }

    #[test]
    fn compact_27b_budget() {
        let cfg = BsgsSubringConfig::everyday80();
        let upload = (cfg.num_ksk_polys() * cfg.n) as u64;
        let mut samples = [upload; 2];
        let mut single = upload;
        let mut cells = 0;
        let mut single_cells = 0;
        let mut exhausted = false;
        // The actual fused dimensions of the 48 GDN and 16 GQA blocks.
        for layer in 0..64 {
            let mixer = if layer % 4 == 3 { 14_336 } else { 16_384 };
            for (k, n) in [(5120, mixer), (6144, 5120), (5120, 34_816), (17_408, 5120)] {
                charge(&mut samples[layer / 32], &mut cells, 9, k, n).unwrap();
                exhausted |= charge(&mut single, &mut single_cells, 9, k, n).is_err();
            }
        }
        assert_eq!(samples, [9_953_280; 2]);
        assert_eq!(cells, 35_094_528);
        assert!(exhausted);
        cells = BSGS_CERTIFIED_LIFETIME_CELLS - 1;
        charge(&mut single, &mut cells, 1, 1, 1).unwrap();
        assert!(charge(&mut samples[0], &mut cells, 1, 1, 1).is_err());
        for cfg in [
            BonsaiRunConfig {
                act_bits: 8,
                ..Default::default()
            },
            BonsaiRunConfig {
                security: SecurityTier::Standard128,
                ..Default::default()
            },
        ] {
            assert!(CompactSessions::new(&cfg, 1).is_err());
        }
    }

    #[test]
    fn registered_compact_projections() {
        let cfg = BonsaiRunConfig {
            chunk_w: 8,
            ..Default::default()
        };
        let ring = BsgsSubringConfig::everyday80();
        let mut sessions = CompactSessions::new(&cfg, 2).unwrap();
        let mut seed = 867;
        let weights = [
            synth_ptq1_weight("mixer", 256, 35, 0.03125, true, &mut seed),
            synth_ptq1_weight("out", 128, 29, 0.125, false, &mut seed),
        ];
        let mut worker = Vec::new();
        let mut registrations = Vec::new();
        let mut buyer = Vec::new();
        for (i, (w, upload)) in weights.iter().zip(sessions.uploads()).enumerate() {
            let iw = w.to_col_max_norm7_int_weight().unwrap();
            let (server, mask) =
                BsgsSubringServerLayer::setup(&ring, &cfg.crs_seed, 7 + i as u64, &iw).unwrap();
            let mut wrong = server.public;
            wrong.w_digest[0] ^= 1;
            assert!(RegisteredProjection::register(w, wrong).is_err());
            registrations.push(RegisteredProjection::register(w, server.public).unwrap());
            let sketch = server
                .build_seeded_sketch(&iw, &SeedSource::OsEntropy, BSGS_SKETCH_TAU)
                .unwrap();
            buyer.push(Some(
                BsgsSketchRecord::new(server.public, mask, sketch).unwrap(),
            ));
            let masks = server.prestage_ksk(upload).unwrap();
            worker.push((server, iw, masks));
        }
        let plan = [
            ProjectionWindow {
                projection: &registrations[0],
                session: 0,
                first: 60,
                rows: 4,
            },
            ProjectionWindow {
                projection: &registrations[1],
                session: 1,
                first: 3,
                rows: 4,
            },
        ];
        let ksk = (ring.num_ksk_polys() * ring.n) as u64;
        assert_eq!(sessions.samples(&plan).unwrap(), [ksk + 1024, ksk + 512]);
        assert!(sessions.samples(&[plan[0], plan[0]]).is_err());
        assert!(sessions
            .samples(&[ProjectionWindow {
                first: 61,
                ..plan[0]
            }])
            .is_err());
        let mut calls = Vec::new();
        let mut epoch = CompactEpoch::prepare(
            &mut sessions,
            &plan,
            |p| {
                Ok((
                    buyer[p.session].take().unwrap(),
                    select(&worker[p.session].2, p),
                ))
            },
            |id, q| {
                calls.push((id, q.layer, q.row_offset, q.active_rows));
                let (srv, iw, masks) = &worker[id];
                let mut response = srv.respond_slice(iw, q, masks)?;
                if q.row_offset == 63 {
                    response.b_star[0] = (response.b_star[0] + 1) % Q_STREAM;
                }
                Ok(response)
            },
        )
        .unwrap();
        let initial = epoch.payload_bytes();
        assert_eq!(epoch.stats().sk_reads, 2);
        assert!(epoch.prepare_weight(&weights[0].clone()).is_err());
        assert!(epoch
            .project_rotated(&weights[0], &[f32::NAN; 256], 1)
            .is_err());
        assert_eq!(epoch.payload_bytes(), initial);
        for rows in [2, 1] {
            epoch.begin_step(rows).unwrap();
            for w in &weights {
                let x: Vec<_> = (0..w.k * rows)
                    .map(|j| {
                        if j >= w.k {
                            0.
                        } else {
                            ((j * 41 % 31) as f32 - 15.) / 7.
                        }
                    })
                    .collect();
                let expected = w
                    .apply_col_quant_rows(&x, rows, ScaleQuantMode::ColMaxNorm7, 10)
                    .unwrap();
                let actual = epoch.project_rotated(w, &x, rows).unwrap();
                assert_eq!(
                    actual.iter().map(|v| v.to_bits()).collect::<Vec<_>>(),
                    expected.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
                );
            }
        }
        assert!(epoch.payload_bytes() < initial);
        assert!(epoch.begin_step(2).is_err());
        assert!(matches!(
            epoch.project_rotated(&weights[0], &[1.; 256], 1),
            Err(InferenceError::StreamRejected(StreamReject::Direct))
        ));
        assert_eq!(epoch.payload_bytes(), 0);
        assert!(epoch.project_rotated(&weights[1], &[1.; 128], 1).is_err());
        let stats = epoch.stats();
        assert_eq!(
            (
                stats.projections,
                stats.stream_queries,
                stats.rejected_queries
            ),
            (4, 5, 1)
        );
        drop(epoch);
        assert_eq!(
            calls,
            [
                (0, 7, 60, 2),
                (1, 8, 3, 2),
                (0, 7, 62, 1),
                (1, 8, 5, 1),
                (0, 7, 63, 1)
            ]
        );
        assert!(sessions.samples(&plan).is_err());
        assert!(sessions.keys.iter().all(|s| s.sk_reads() == 1));
    }
}
