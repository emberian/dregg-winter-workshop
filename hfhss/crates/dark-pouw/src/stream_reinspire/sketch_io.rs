// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Weight-free client state for one packed `StreamReinsPIRe` layer.
//!
//! - [`PackedSketchRecord`]: the canonical binary record of a packed layer (layer record, public mask
//!   `A_1, A_2`, private [`PackedDirectStreamSketch`]): everything a client needs to verify and decrypt
//!   the layer's replies, with no weights.
//! - Linear sketch setup: `u_t = W rho_t` and `c_t = H'^T rho_t` are `F_q`-linear in the probe, so a
//!   client splits fresh probes into additive shares `rho = rho_1 + ... + rho_m`, sends share `i` to
//!   weight holder `i`, and sums the returned images ([`PackedDirectStreamSketch::from_linear_shares`]).
//!   The client downloads no weights and runs no packing chain. A holder sees one uniform share; the
//!   probes stay hidden unless every holder pools its share (with the worker being checked).
//!
//! A dishonest holder can only make the sketch reject honest replies (a liveness fault that the
//! failover judge attributes to the sketch, not the worker): any one share it did not see keeps
//! `<rho, delta>` uniform for every `delta != 0`, so forged images do not let a wrong `b*` through.

use super::*;

/// Magic of an encoded [`PackedSketchRecord`].
pub const PACKED_SKETCH_RECORD_MAGIC: &[u8; 8] = b"HFPSK\x01\0\0";

/// Probe images a weight holder returns for probes (or shares of probes) it was handed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedProbeImages {
    /// `u[t]`: `packed_rows * k` residues.
    pub u: Vec<Vec<u64>>,
    /// `c_rows[row_slot][t][l]`: `ring_n` residues.
    pub c_rows: Vec<Vec<Vec<Vec<u64>>>>,
}

impl PackedDirectStreamSketch {
    /// The images `(u, c_rows)` of explicit probes. Run by a weight holder on a share of the client's probes.
    pub fn probe_images(
        plp: &PackedStreamLayerParams,
        w: &IntWeight,
        probes: &[Vec<u64>],
    ) -> Result<PackedProbeImages, StreamError> {
        let sk = Self::build_with_probes(plp, w, probes.to_vec())?;
        Ok(PackedProbeImages { u: sk.u, c_rows: sk.c_rows })
    }

    /// `parties` additive shares of `tau` fresh uniform probes (`shares[party][t]`). Their sum is the
    /// probe set; any `parties - 1` shares are independent of it.
    pub fn sample_probe_shares(
        plp: &PackedStreamLayerParams,
        tau: usize,
        parties: usize,
        entropy: &SeedSource,
    ) -> Result<Vec<Vec<Vec<u64>>>, StreamError> {
        if tau == 0 || tau > 64 || parties == 0 {
            return Err(StreamError::Shape);
        }
        let total = plp.packed_rows * plp.base.n_cols;
        let seed = entropy.draw(b"dark-pouw/stream-reinspire/packed-probe-shares");
        Ok((0..parties)
            .map(|i| {
                let mut h = Ts::new(ds::FREIVALDS);
                h.absorb(&seed).absorb(&plp.digest()).absorb_u64(i as u64);
                let mut st = h.reader();
                (0..tau).map(|_| (0..total).map(|_| st.next_below(Q_STREAM)).collect()).collect()
            })
            .collect())
    }

    /// The sketch on probes `sum_i shares[i]` from each holder's images of its share: `u = sum u_i`,
    /// `c = sum c_i`. Equals [`Self::build_with_probes`] on the summed probes when every holder is honest.
    pub fn from_linear_shares(
        plp: &PackedStreamLayerParams,
        shares: &[Vec<Vec<u64>>],
        images: &[PackedProbeImages],
    ) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        p.validate()?;
        let (rows, k, n_cols, n, ell) = (plp.packed_rows, plp.base.k, plp.base.n_cols, p.n, p.ell);
        let tau = shares.first().map_or(0, Vec::len);
        let canon = |v: &[u64], len: usize| v.len() == len && v.iter().all(|&x| x < Q_STREAM);
        if tau == 0
            || shares.len() != images.len()
            || shares.iter().any(|s| s.len() != tau || s.iter().any(|r| !canon(r, rows * n_cols)))
            || images.iter().any(|im| {
                im.u.len() != tau
                    || im.u.iter().any(|u| !canon(u, rows * k))
                    || im.c_rows.len() != rows
                    || im.c_rows.iter().any(|ct| {
                        ct.len() != tau || ct.iter().any(|cl| cl.len() != ell || cl.iter().any(|c| !canon(c, n)))
                    })
            })
        {
            return Err(StreamError::Shape);
        }
        let sum = |a: &mut [u64], b: &[u64]| a.iter_mut().zip(b).for_each(|(x, &y)| *x = addq(*x, y));
        let mut rho = shares[0].clone();
        let mut u = images[0].u.clone();
        let mut c_rows = images[0].c_rows.clone();
        for (sh, im) in shares.iter().zip(images).skip(1) {
            for t in 0..tau {
                sum(&mut rho[t], &sh[t]);
                sum(&mut u[t], &im.u[t]);
            }
            for (acc_row, img_row) in c_rows.iter_mut().zip(&im.c_rows) {
                for (acc_t, img_t) in acc_row.iter_mut().zip(img_row) {
                    for (acc_l, img_l) in acc_t.iter_mut().zip(img_t) {
                        sum(acc_l, img_l);
                    }
                }
            }
        }
        Ok(Self {
            params: *p,
            layer: plp.base.layer,
            packed_rows: rows,
            k,
            n_cols,
            block_cols: plp.block_cols,
            rho,
            u,
            c_rows,
            retired: AtomicBool::new(false),
        })
    }

    /// Whether this sketch was built for `plp`'s geometry.
    pub fn matches(&self, plp: &PackedStreamLayerParams) -> bool {
        (self.params, self.layer, self.packed_rows, self.k, self.n_cols, self.block_cols)
            == (plp.base.params, plp.base.layer, plp.packed_rows, plp.base.k, plp.base.n_cols, plp.block_cols)
    }
}

/// One packed layer's weight-free client record: layer record, public mask, private sketch.
///
/// **Private to its client**: the sketch's probes are the soundness of the check. Canonical
/// little-endian encoding; [`Self::decode`] accepts exactly the output of [`Self::encode`], re-derives
/// the packed geometry and re-checks the mask digest.
pub struct PackedSketchRecord {
    pub layer: PackedStreamLayerParams,
    pub mask: StreamMaskPublic,
    pub sketch: PackedDirectStreamSketch,
}

impl PackedSketchRecord {
    pub fn new(
        layer: PackedStreamLayerParams,
        mask: StreamMaskPublic,
        sketch: PackedDirectStreamSketch,
    ) -> Result<Self, BundleError> {
        let n = layer.base.params.n;
        if !sketch.matches(&layer)
            || mask.a1.len() != layer.out_blocks
            || mask.a2.len() != layer.out_blocks
            || mask.a1.iter().chain(&mask.a2).any(|a| a.len() != n)
            || packed_mask_public_digest(
                &layer.base.params,
                &layer.base.seed,
                layer.base.layer,
                layer.packed_rows,
                layer.block_cols,
                &layer.base.w_digest,
                &mask.a1,
                &mask.a2,
            ) != layer.base.mask_digest
        {
            return Err(BundleError::Invalid);
        }
        Ok(Self { layer, mask, sketch })
    }

    fn residue_count(layer: &PackedStreamLayerParams, tau: usize) -> Option<usize> {
        let (n, ell, rows) = (layer.base.params.n, layer.base.params.ell, layer.packed_rows);
        let mask = 2usize.checked_mul(layer.out_blocks)?.checked_mul(n)?;
        let rho = tau.checked_mul(rows)?.checked_mul(layer.base.n_cols)?;
        let u = tau.checked_mul(rows)?.checked_mul(layer.base.k)?;
        let c = rows.checked_mul(tau)?.checked_mul(ell)?.checked_mul(n)?;
        mask.checked_add(rho)?.checked_add(u)?.checked_add(c)
    }

    /// Encoded size for a layer and probe count, without building anything.
    pub fn encoded_len_for(layer: &PackedStreamLayerParams, tau: usize) -> Option<usize> {
        let mut header = Vec::new();
        encode_layer_record(&layer.base, &mut header);
        Some(8 + header.len() + 12 + (Self::residue_count(layer, tau)? * STREAM_Q_BITS as usize).div_ceil(8))
    }

    /// Refuses a retired sketch: a reload must never forget a relation failure.
    pub fn encode(&self) -> Result<Vec<u8>, BundleError> {
        if self.sketch.is_retired() {
            return Err(BundleError::Retired);
        }
        let tau = self.sketch.rho.len();
        let count = Self::residue_count(&self.layer, tau).ok_or(BundleError::Invalid)?;
        let mut flat = Vec::with_capacity(count);
        for a in self.mask.a1.iter().chain(&self.mask.a2) {
            flat.extend_from_slice(a);
        }
        flat.extend(self.sketch.rho.iter().flatten());
        flat.extend(self.sketch.u.iter().flatten());
        flat.extend(self.sketch.c_rows.iter().flatten().flatten().flatten());
        debug_assert_eq!(flat.len(), count);
        let mut o = Vec::with_capacity(Self::encoded_len_for(&self.layer, tau).unwrap_or(0));
        o.extend_from_slice(PACKED_SKETCH_RECORD_MAGIC);
        encode_layer_record(&self.layer.base, &mut o);
        for v in [self.layer.packed_rows as u32, self.layer.block_cols as u32, tau as u32] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&pack_bits(&flat, STREAM_Q_BITS));
        Ok(o)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, BundleError> {
        let mut r = Reader(bytes);
        if r.take(8)? != PACKED_SKETCH_RECORD_MAGIC {
            return Err(BundleError::Magic);
        }
        let base = decode_layer_record(&mut r)?;
        let (packed_rows, block_cols, tau) = (r.u32()? as usize, r.u32()? as usize, r.u32()? as usize);
        let (n, ell) = (base.params.n, base.params.ell);
        if packed_rows == 0
            || block_cols == 0
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > n)
            || tau == 0
            || tau > 64
            || base.max_rows != packed_rows
        {
            return Err(BundleError::Invalid);
        }
        let layer = PackedStreamLayerParams {
            base,
            packed_rows,
            block_cols,
            k_tiles: base.k.div_ceil(block_cols),
            out_blocks: (packed_rows * base.n_cols).div_ceil(n),
        };
        let count = Self::residue_count(&layer, tau).ok_or(BundleError::Invalid)?;
        let body_len = count.checked_mul(STREAM_Q_BITS as usize).ok_or(BundleError::Invalid)?.div_ceil(8);
        if r.0.len() < body_len {
            return Err(BundleError::Truncated);
        }
        if r.0.len() > body_len {
            return Err(BundleError::TrailingBytes);
        }
        let flat = unpack_bits(r.0, STREAM_Q_BITS, count).ok_or(BundleError::Invalid)?;
        if flat.iter().any(|&v| v >= Q_STREAM) {
            return Err(BundleError::Invalid);
        }
        let mut it = flat.into_iter();
        let mut take = |len: usize| -> Vec<u64> { it.by_ref().take(len).collect() };
        let blocks = layer.out_blocks;
        let a1 = (0..blocks).map(|_| take(n)).collect();
        let a2 = (0..blocks).map(|_| take(n)).collect();
        let rho = (0..tau).map(|_| take(packed_rows * base.n_cols)).collect();
        let u = (0..tau).map(|_| take(packed_rows * base.k)).collect();
        let c_rows = (0..packed_rows).map(|_| (0..tau).map(|_| (0..ell).map(|_| take(n)).collect()).collect()).collect();
        let sketch = PackedDirectStreamSketch {
            params: base.params,
            layer: base.layer,
            packed_rows,
            k: base.k,
            n_cols: base.n_cols,
            block_cols,
            rho,
            u,
            c_rows,
            retired: AtomicBool::new(false),
        };
        Self::new(layer, StreamMaskPublic { a1, a2 }, sketch)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    const CRS: Digest = [0x2b; 32];

    fn weight(k: usize, n: usize, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % 15) as i64 - 7) as i8).collect();
        IntWeight::from_integers(k, n, w).expect("weight shape")
    }

    #[test]
    fn two_holder_linear_shares_equal_the_local_sketch_and_verify() {
        let mut rng = SplitMix64::new(0x11AE_A125);
        let p = StreamParams::insecure_test(128);
        let (k, n_cols, rows) = (32usize, 40usize, 4usize);
        let w = weight(k, n_cols, &mut rng);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 5, &w, rows, 16).unwrap();
        let plp = srv.public;
        let shares = PackedDirectStreamSketch::sample_probe_shares(&plp, STREAM_SKETCH_TAU, 2, &SeedSource::OsEntropy).unwrap();
        // Each holder sees one share and the public weights.
        let images: Vec<PackedProbeImages> =
            shares.iter().map(|s| PackedDirectStreamSketch::probe_images(&plp, &w, s).unwrap()).collect();
        let combined = PackedDirectStreamSketch::from_linear_shares(&plp, &shares, &images).unwrap();
        let rho: Vec<Vec<u64>> =
            (0..STREAM_SKETCH_TAU).map(|t| shares[0][t].iter().zip(&shares[1][t]).map(|(&a, &b)| addq(a, b)).collect()).collect();
        let local = PackedDirectStreamSketch::build_with_probes(&plp, &w, rho).unwrap();
        assert_eq!((&combined.rho, &combined.u, &combined.c_rows), (&local.rho, &local.u, &local.c_rows));

        let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x: Vec<i8> = (0..rows * k).map(|_| ((rng.next_u64() % 7) as i64 - 3) as i8).collect();
        let (q, pending) = session.query_packed_rows(&plp, &x, rows).unwrap();
        let (resp, _, _) = srv.respond_packed_rows(&w, &q, &session.upload()[0]).unwrap();
        let mut bad = resp.clone();
        bad.b_star[3] = addq(bad.b_star[3], 1);
        assert!(!combined.verify_packed(&plp, pending.centered(), &bad.b_star, &session.upload()[0]));
        assert_eq!(session.sk_reads(), 0);
        let fresh = PackedDirectStreamSketch::from_linear_shares(&plp, &shares, &images).unwrap();
        let y = session.verify_and_decrypt_packed(pending, &plp, &resp, &mask, &fresh).unwrap();
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let truth: Vec<i64> = exact_int_gemm(&xi, &w.w, rows, k, n_cols).into_iter().map(|v| v as i64).collect();
        assert_eq!(y, truth);
    }

    #[test]
    fn record_round_trips_and_refuses_tamper_and_retired_sketches() {
        let mut rng = SplitMix64::new(0x5E1A_11CE);
        let p = StreamParams::insecure_test(64);
        let w = weight(24, 30, &mut rng);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 8, &w, 2, 32).unwrap();
        let sketch = PackedDirectStreamSketch::build(&srv.public, &w, &SeedSource::OsEntropy).unwrap();
        let rec = PackedSketchRecord::new(srv.public, mask.clone(), sketch).unwrap();
        let bytes = rec.encode().unwrap();
        assert_eq!(Some(bytes.len()), PackedSketchRecord::encoded_len_for(&srv.public, STREAM_SKETCH_TAU));
        let back = PackedSketchRecord::decode(&bytes).unwrap();
        assert_eq!(back.layer, rec.layer);
        assert!(back.mask.a1 == rec.mask.a1 && back.mask.a2 == rec.mask.a2);
        assert_eq!(back.encode().unwrap(), bytes);

        assert_eq!(PackedSketchRecord::decode(&bytes[..bytes.len() - 1]).err(), Some(BundleError::Truncated));
        let mut long = bytes.clone();
        long.push(0);
        assert_eq!(PackedSketchRecord::decode(&long).err(), Some(BundleError::TrailingBytes));
        // A flipped mask bit breaks the mask digest.
        let mask_at = bytes.len() - PackedSketchRecord::residue_count(&srv.public, STREAM_SKETCH_TAU).unwrap() * 58 / 8;
        let mut flipped = bytes.clone();
        flipped[mask_at + 1] ^= 1;
        assert!(PackedSketchRecord::decode(&flipped).is_err());

        // Retire it with a wrong relation, then persisting is refused.
        let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x = vec![1i8; 2 * 24];
        let (q, pending) = session.query_packed_rows(&srv.public, &x, 2).unwrap();
        let (mut resp, _, _) = srv.respond_packed_rows(&w, &q, &session.upload()[0]).unwrap();
        resp.b_star[0] = addq(resp.b_star[0], 1);
        assert!(!back.sketch.verify_packed(&srv.public, pending.centered(), &resp.b_star, &session.upload()[0]));
        assert_eq!(back.encode().err(), Some(BundleError::Retired));
    }
}
