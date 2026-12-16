// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Contract each public digit spectrum against several independent uploads.
//! No client secrets, probes or activations enter this computation.

use super::*;

/// Public key-switch upload spectra, reusable for all matrices in a model.
/// Entries and results have the same order as the caller's uploads. The
/// caller must bind that order and the common CRS to the corresponding jobs.
///
/// With B uploads the retained Shoup tables use 16 * B * n * num_ksk_polys
/// bytes of coefficients. Chunk large admission queues before construction
/// to bound the number of resident keys. No layer digit spectra persist.
pub struct BsgsEpochBatch {
    cfg: BsgsSubringConfig,
    // [key polynomial in BsgsSubringKskUpload::polys order][buyer]
    hats: Vec<Vec<ntt_q_simd::ShoupPoly>>,
}

impl BsgsEpochBatch {
    pub fn new(
        cfg: &BsgsSubringConfig,
        uploads: &[BsgsSubringKskUpload],
    ) -> Result<Self, StreamError> {
        cfg.validate()?;
        if uploads.is_empty() || uploads.iter().any(|k| !k.is_canonical(cfg)) {
            return Err(StreamError::Shape);
        }
        let ntt = NttQ::for_degree(cfg.n);
        let hats = par_map(cfg.num_ksk_polys(), |i| {
            let (key, limb) = (i / cfg.ell, i % cfg.ell);
            uploads
                .iter()
                .map(|k| {
                    let polys = if key < cfg.b1 {
                        &k.b1[key]
                    } else {
                        &k.b2[key - cfg.b1]
                    };
                    let mut poly = polys[limb].clone();
                    ntt.fwd(&mut poly);
                    ntt_q_simd::ShoupPoly::from_canonical(&poly)
                })
                .collect()
        });
        Ok(Self { cfg: *cfg, hats })
    }

    /// One layer at a time. For B uploads, the forward digit transform count
    /// is layer.digit_ntts_per_epoch(), independent of B. Each output block
    /// still needs B inverse transforms and B independent contractions.
    pub fn prestage(
        &self,
        layer: &BsgsSubringServerLayer,
    ) -> Result<Vec<BsgsPrestagedMasks>, StreamError> {
        self.prestage_blocks(&layer.engine, layer.blocks(), layer.public.n_cols)
    }

    /// Deliver each output block in order, as one polynomial per upload.
    /// After a sink error discard any partial result. At most two blocks
    /// per pool worker are staged before the next delivery. Beyond the
    /// keys and compiled inputs, temporary storage is O(B * threads * n).
    pub fn stream(
        &self,
        layer: &BsgsSubringServerLayer,
        emit: impl FnMut(usize, Vec<Vec<u64>>) -> Result<(), StreamError>,
    ) -> Result<(), StreamError> {
        self.for_blocks(&layer.engine, layer.blocks(), layer.public.n_cols, emit)
    }

    /// Contract a block slice read from the public cache. Its order,
    /// model binding and CRS are caller responsibilities, just as for
    /// the single-upload BsgsSubringEngine::prestage_ksk entry point.
    pub fn prestage_blocks(
        &self,
        engine: &BsgsSubringEngine,
        blocks: &[BsgsCompiledBlock],
        n_cols: usize,
    ) -> Result<Vec<BsgsPrestagedMasks>, StreamError> {
        let mut result: Vec<_> = (0..self.hats[0].len())
            .map(|_| BsgsPrestagedMasks {
                d_feat: self.cfg.d_feat,
                t_slots: self.cfg.t_slots(),
                n_cols,
                m_blocks: Vec::with_capacity(blocks.len()),
            })
            .collect();
        self.for_blocks(engine, blocks, n_cols, |_, polys| {
            for (dst, poly) in result.iter_mut().zip(polys) {
                dst.m_blocks.push(poly);
            }
            Ok(())
        })?;
        Ok(result)
    }

    fn for_blocks(
        &self,
        engine: &BsgsSubringEngine,
        blocks: &[BsgsCompiledBlock],
        n_cols: usize,
        mut emit: impl FnMut(usize, Vec<Vec<u64>>) -> Result<(), StreamError>,
    ) -> Result<(), StreamError> {
        let cfg = &self.cfg;
        let width = cfg.ell * cfg.n;
        if engine.config != *cfg
            || blocks.len() != n_cols.div_ceil(cfg.d_feat)
            || blocks
                .iter()
                .any(|b| b.d1.len() != cfg.b2 * cfg.b1 * width || b.d2.len() != cfg.b2 * width)
        {
            return Err(StreamError::Shape);
        }
        let window = crate::par::num_threads().saturating_mul(2);
        for (i, chunk) in blocks.chunks(window).enumerate() {
            let polys = par_map(chunk.len(), |j| self.block(engine, &chunk[j]));
            for (j, per_buyer) in polys.into_iter().enumerate() {
                emit(i * window + j, per_buyer)?;
            }
        }
        Ok(())
    }

    fn block(&self, engine: &BsgsSubringEngine, block: &BsgsCompiledBlock) -> Vec<Vec<u64>> {
        let cfg = &self.cfg;
        let n = cfg.n;
        let buyers = self.hats[0].len();
        let mut mask = vec![vec![0; n]; buyers];
        let mut baby = vec![vec![0; n]; buyers];
        let mut digit = vec![0; n];

        // Each digit enters one transform, then all uploads consume it while
        // it is hot. Each multiply-add reduces into [0, 2q) independently.
        let mut accumulate = |digits: &[i8], first: usize, dst: &mut [Vec<u64>]| {
            for (l, coeffs) in digits.chunks_exact(n).enumerate() {
                for (out, &v) in digit.iter_mut().zip(coeffs) {
                    *out = res_small(v as i64);
                }
                engine.ntt.fwd(&mut digit);
                for (acc, key) in dst.iter_mut().zip(&self.hats[first + l]) {
                    ntt_q_simd::pointwise_mul_shoup_acc_lazy(acc, &digit, &key.w, &key.ws62);
                }
            }
        };
        let step = cfg.ell * n;
        for p in 0..cfg.b2 {
            for buf in &mut baby {
                buf.fill(0);
            }
            let offset = p * cfg.b1 * step;
            accumulate(&block.d1[offset..offset + cfg.b1 * step], 0, &mut baby);
            let perm = &engine.perm_giant[p];
            for (out, inner) in mask.iter_mut().zip(&baby) {
                for (v, &src) in out.iter_mut().zip(perm) {
                    *v = addq(*v, red_q(inner[src]));
                }
            }
            accumulate(
                &block.d2[p * step..(p + 1) * step],
                (cfg.b1 + p) * cfg.ell,
                &mut mask,
            );
            for out in &mut mask {
                for v in out {
                    *v = red_q(*v);
                }
            }
        }
        for poly in &mut mask {
            engine.ntt.inv(poly);
        }
        mask
    }
}

pub(super) fn prestage_single(
    engine: &BsgsSubringEngine,
    blocks: &[BsgsCompiledBlock],
    n_cols: usize,
    ksk: &BsgsSubringKskUpload,
) -> Result<BsgsPrestagedMasks, StreamError> {
    let batch = BsgsEpochBatch::new(&engine.config, std::slice::from_ref(ksk))?;
    let mut result = batch.prestage_blocks(engine, blocks, n_cols)?;
    Ok(result.remove(0))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bsgs_batch_masks_match_shifted_adjoint_and_individual_uploads() {
        let cfg = BsgsSubringConfig::insecure_test(32, 8, 4, 2).unwrap();
        let seed = [19; 32];
        let mut uploads: Vec<_> = (0..3u8)
            .map(|i| {
                BsgsSubringSession::new(&cfg, &seed, &SeedSource::FixedForBenchmark(&[i; 32]))
                    .unwrap()
                    .ksk()
                    .clone()
            })
            .collect();
        let batch = BsgsEpochBatch::new(&cfg, &uploads).unwrap();
        for (id, k, n) in [(0, 19, 21), (1, 31, 9)] {
            let w =
                IntWeight::from_integers(k, n, (0..k * n).map(|i| (i % 23) as i8 - 11).collect())
                    .unwrap();
            let (layer, _) = BsgsSubringServerLayer::setup(&cfg, &seed, id, &w).unwrap();
            let result = batch.prestage(&layer).unwrap();
            assert_eq!(result.len(), uploads.len());
            for (mask, ksk) in result.iter().zip(&uploads) {
                assert_eq!(mask.m_blocks, layer.prestage_ksk(ksk).unwrap().m_blocks);
            }
            // Independent oracle: shift the upload instead of the masks
            // and check every live slot against a row of the transpose.
            for j in 0..n {
                let h = layer.extract_h0_col(j).unwrap();
                for (mask, ksk) in result.iter().zip(&uploads) {
                    for t in 0..cfg.t_slots() {
                        let shifted: Vec<_> = ksk
                            .polys()
                            .flat_map(|p| bsgs_subring_shift_inv(p, cfg.d_feat, t))
                            .collect();
                        assert_eq!(
                            dot_q(&h, &shifted),
                            mask.m_blocks[j / cfg.d_feat][t * cfg.d_feat + j % cfg.d_feat]
                        );
                    }
                }
            }
            let mut seen = 0;
            let status = batch.stream(&layer, |i, polys| {
                assert_eq!(i, seen);
                for (poly, expected) in polys.iter().zip(&result) {
                    assert_eq!(poly, &expected.m_blocks[i]);
                }
                seen += 1;
                if seen == 2 {
                    Err(StreamError::Weight)
                } else {
                    Ok(())
                }
            });
            assert_eq!(status, Err(StreamError::Weight));
            assert_eq!(seen, 2);
        }
        assert!(matches!(
            BsgsEpochBatch::new(&cfg, &[]),
            Err(StreamError::Shape)
        ));
        uploads[1].b2[0][1][0] = Q_STREAM;
        assert!(matches!(
            BsgsEpochBatch::new(&cfg, &uploads),
            Err(StreamError::Shape)
        ));
    }
}
