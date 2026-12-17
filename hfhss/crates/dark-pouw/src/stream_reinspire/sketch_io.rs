// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Weight-free client state and zero-collusion sketch setup for one packed `StreamReinsPIRe` layer.
//!
//! - [`PackedSketchRecord`]: the canonical binary record of a packed layer (layer record, public mask
//!   `A_1, A_2`, private [`PackedDirectStreamSketch`]): everything a client needs to verify and decrypt
//!   the layer's replies, with no weights.
//! - **Preferred zero-collusion sketch setup paths**:
//!   1. **Local `< 32 MiB` streaming build** ([`PackedDirectStreamSketch::build_with_probes_streaming`] /
//!      [`PackedStreamServerLayer::setup_and_build_sketch_streaming`]): builds directly from streamed public
//!      weights with zero external providers.
//!   2. **1-server Merkle-authenticated RAA PIR** ([`MerkleRaaSketchDb`] +
//!      [`fetch_raa_sketch_via_single_server_pir`]): eliminates the 2-provider non-collusion assumption.
//!      Anyone deterministically derives the public RAA code (`r = 4` repetition, two `TurboSHAKE256`-seeded
//!      permutations, two prefix-sum accumulators over `F_{Q_STREAM}`, matching `Hfhss/RaaMvmdSound.lean`),
//!      commits all `M = 4 * packed_rows * n_cols` coded probe images under a 32-byte `TurboSHAKE256`
//!      Merkle root `raa_sketch_root`, and serves them over 1-server Ring-LWE PIR. A zero-weight client
//!      privately retrieves `t` secret indices using a single-use ephemeral PIR session, verifies every
//!      record's Merkle proof against the pinned `raa_sketch_root`, and linearly combines them with secret
//!      nonzero weights `alpha_s in F_{Q_STREAM}^*` into a valid [`PackedDirectStreamSketch`] — safe even
//!      against a single 100%-hostile server colluding with the inference worker.
//! - **Legacy / pinned-cohort-only multi-provider linear shares**
//!   ([`PackedDirectStreamSketch::from_linear_shares`]): splits probes into additive shares across `m`
//!   independent holders. In an open permissionless network, a Sybil operator can run all share holders
//!   and the worker, sum `rho_1 + ... + rho_m = rho`, and forge in `ker(rho)`. Prefer the `< 32 MiB`
//!   local streaming build or 1-server Merkle-authenticated RAA PIR instead.

use super::*;

/// Magic of an encoded [`PackedSketchRecord`].
pub const PACKED_SKETCH_RECORD_MAGIC: &[u8; 8] = b"HFPSK\x02\0\0";
const PACKED_RECORD_INTEGRITY_DOMAIN: &[u8] = b"dark-pouw/stream-reinspire/packed-record-integrity/v1";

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
        let g = sk.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        Ok(PackedProbeImages { u: g.u.clone(), c_rows: g.c_rows.clone() })
    }

    /// **Legacy / pinned-cohort-only**: draws `parties` additive shares of `tau` fresh uniform probes
    /// (`shares[party][t]`). Their sum is the probe set; any `parties - 1` shares are independent of it.
    ///
    /// Unsafe in an open permissionless network where one Sybil operator can register all share holders
    /// and the worker (`sum rho_i = rho`). Prefer `(1)` the `< 32 MiB` local streaming build
    /// ([`Self::build_with_probes_streaming`]) or `(2)` 1-server zero-collusion Merkle-authenticated RAA PIR
    /// ([`fetch_raa_sketch_via_single_server_pir`]).
    pub fn sample_probe_shares(
        plp: &PackedStreamLayerParams,
        tau: usize,
        parties: usize,
        entropy: &SeedSource,
    ) -> Result<Vec<Vec<Vec<u64>>>, StreamError> {
        plp.check_ranges()?;
        if tau < STREAM_MIN_SKETCH_TAU || tau > 64 || parties == 0 {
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

    /// **Legacy / pinned-cohort-only**: combines additive probe-share images (`u = sum u_i`, `c = sum c_i`)
    /// into a sketch on `sum_i shares[i]`.
    ///
    /// Requires a non-collusion assumption across the share providers (weak in an open permissionless
    /// network where a Sybil operator can run all share providers plus the inference worker and forge in
    /// `ker(rho)`). Prefer `(1)` the `< 32 MiB` local streaming build
    /// ([`Self::build_with_probes_streaming`] / [`PackedStreamServerLayer::setup_and_build_sketch_streaming`])
    /// or `(2)` 1-server zero-collusion Merkle-authenticated RAA PIR
    /// ([`fetch_raa_sketch_via_single_server_pir`]).
    pub fn from_linear_shares(
        plp: &PackedStreamLayerParams,
        shares: &[Vec<Vec<u64>>],
        images: &[PackedProbeImages],
    ) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        plp.check_ranges()?;
        let (rows, k, n_cols, n, ell) = (plp.packed_rows, plp.base.k, plp.base.n_cols, p.n, p.ell);
        let tau = shares.first().map_or(0, Vec::len);
        let canon = |v: &[u64], len: usize| v.len() == len && v.iter().all(|&x| x < Q_STREAM);
        if tau < STREAM_MIN_SKETCH_TAU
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
        Ok(Self::new_internal(
            *p,
            plp.base.layer,
            rows,
            k,
            n_cols,
            plp.block_cols,
            rho,
            u,
            c_rows,
            false,
        ))
    }

    /// Whether this sketch was built for `plp`'s geometry.
    pub fn matches(&self, plp: &PackedStreamLayerParams) -> bool {
        (self.params, self.layer, self.packed_rows, self.k, self.n_cols, self.block_cols)
            == (plp.base.params, plp.base.layer, plp.packed_rows, plp.base.k, plp.base.n_cols, plp.block_cols)
    }

    pub(crate) fn has_valid_shapes(&self) -> bool {
        let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let (rows, k, n_cols, tau, ell, n) = (
            self.packed_rows,
            self.k,
            self.n_cols,
            self.tau_count,
            self.params.ell,
            self.params.n,
        );
        if tau < STREAM_MIN_SKETCH_TAU
            || rows == 0
            || k == 0
            || n_cols == 0
            || g.rho.len() != tau
            || g.u.len() != tau
            || g.c_rows.len() != rows
        {
            return false;
        }
        g.rho.iter().all(|r| r.len() == rows * n_cols)
            && g.u.iter().all(|u| u.len() == rows * k)
            && g.c_rows.iter().all(|ct| {
                ct.len() == tau && ct.iter().all(|cl| cl.len() == ell && cl.iter().all(|c| c.len() == n))
            })
    }

    /// Whether some row slot is left unchecked: a probe that is zero on a row's outputs, a zero scan image
    /// or a zero packing image for a row (the relation of that row reads `0 == 0` or ignores `b*`), a probe
    /// repeated (fewer independent probes than stored), or vectors of the wrong shape. A sketch built from a
    /// nonzero weight on uniform probes is degenerate with probability about `rows * tau / q`; an all-zero
    /// weight always is.
    pub fn is_degenerate(&self) -> bool {
        let zero = |v: &[u64]| v.iter().all(|&x| x == 0);
        let g = self.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let (rows, k, n_cols, tau) = (self.packed_rows, self.k, self.n_cols, self.tau_count);
        if tau < STREAM_MIN_SKETCH_TAU
            || rows == 0
            || k == 0
            || n_cols == 0
            || g.rho.len() != tau
            || g.u.len() != tau
            || g.c_rows.len() != rows
        {
            return true;
        }
        g.rho.iter().any(|r| r.len() != rows * n_cols || r.chunks(n_cols).any(|row| zero(row)))
            || g.u.iter().any(|u| u.len() != rows * k || u.chunks(k).any(|row| zero(row)))
            || g.c_rows.iter().any(|ct| ct.len() != tau || ct.iter().any(|cl| cl.iter().all(|c| zero(c.as_slice()))))
            || (0..tau).any(|i| (0..i).any(|j| g.rho[i] == g.rho[j]))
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
    /// Decoded u64 payload of this one verification record. Does not
    /// count the encoded file, allocation overhead or temporary buffers.
    pub fn decoded_residue_bytes(&self) -> usize {
        let g = self.sketch.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let words: usize = self.mask.a1.iter().chain(&self.mask.a2)
            .chain(&g.rho).chain(&g.u)
            .chain(g.c_rows.iter().flatten().flatten())
            .map(Vec::len)
            .sum();
        words * std::mem::size_of::<u64>()
    }

    pub fn new(
        layer: PackedStreamLayerParams,
        mask: StreamMaskPublic,
        sketch: PackedDirectStreamSketch,
    ) -> Result<Self, BundleError> {
        let n = layer.base.params.n;
        let invalid_sketch = if sketch.is_retired() {
            !sketch.has_valid_shapes()
        } else {
            sketch.is_degenerate()
        };
        if layer.check_ranges().is_err()
            || !sketch.matches(&layer)
            || invalid_sketch
            || !mask.is_canonical(n, layer.out_blocks)
            || mask.is_zero()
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

    /// The checks of [`Self::new`] that depend on the content alone, for a record assembled field by field:
    /// a zero or non-canonical mask, or a sketch that leaves a row unchecked.
    pub fn is_degenerate(&self) -> bool {
        !self.sketch.matches(&self.layer)
            || self.sketch.is_degenerate()
            || !self.mask.is_canonical(self.layer.base.params.n, self.layer.out_blocks)
            || self.mask.is_zero()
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
        if layer.check_ranges().is_err() || !(STREAM_MIN_SKETCH_TAU..=64).contains(&tau) {
            return None;
        }
        let mut header = Vec::new();
        encode_layer_record(&layer.base, &mut header);
        let packed = Self::residue_count(layer, tau)?.checked_mul(STREAM_Q_BITS as usize)?.div_ceil(8);
        8usize.checked_add(1 + 32 + 12 + SKETCH_INTEGRITY_BYTES)?.checked_add(header.len())?.checked_add(packed)
    }

    /// The explicit retired flag is covered by the full-body digest and survives a round trip.
    pub fn encode(&self) -> Result<Vec<u8>, BundleError> {
        let tau = self.sketch.probes();
        let g = self.sketch.probes_inner.read().unwrap_or_else(|e| e.into_inner());
        let count = Self::residue_count(&self.layer, tau).ok_or(BundleError::Invalid)?;
        let mut flat = Vec::with_capacity(count);
        for a in self.mask.a1.iter().chain(&self.mask.a2) {
            flat.extend_from_slice(a);
        }
        flat.extend(g.rho.iter().flatten());
        flat.extend(g.u.iter().flatten());
        flat.extend(g.c_rows.iter().flatten().flatten().flatten());
        debug_assert_eq!(flat.len(), count);
        let mut o = Vec::with_capacity(Self::encoded_len_for(&self.layer, tau).unwrap_or(0));
        o.extend_from_slice(PACKED_SKETCH_RECORD_MAGIC);
        o.push(self.sketch.is_retired() as u8);
        encode_layer_record(&self.layer.base, &mut o);
        o.extend_from_slice(&self.layer.digest());
        for v in [self.layer.packed_rows as u32, self.layer.block_cols as u32, tau as u32] {
            o.extend_from_slice(&v.to_le_bytes());
        }
        o.extend_from_slice(&pack_bits(&flat, STREAM_Q_BITS));
        let tag = sketch_body_digest(PACKED_RECORD_INTEGRITY_DOMAIN, &o);
        o.extend_from_slice(&tag);
        Ok(o)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, BundleError> {
        let mut r = Reader(bytes);
        if r.take(8)? != PACKED_SKETCH_RECORD_MAGIC {
            return Err(BundleError::Magic);
        }
        let retired = match r.take(1)?[0] {
            0 => false,
            1 => true,
            _ => return Err(BundleError::Invalid),
        };
        let base = decode_layer_record(&mut r)?;
        let encoded_layer_digest = r.digest()?;
        let (packed_rows, block_cols, tau) = (r.u32()? as usize, r.u32()? as usize, r.u32()? as usize);
        let (n, ell) = (base.params.n, base.params.ell);
        if packed_rows == 0
            || block_cols == 0
            || packed_rows.checked_mul(block_cols).is_none_or(|v| v > n)
            || !(STREAM_MIN_SKETCH_TAU..=64).contains(&tau)
            || base.max_rows != packed_rows
        {
            return Err(BundleError::Invalid);
        }
        let entries = packed_rows.checked_mul(base.n_cols).ok_or(BundleError::Invalid)?;
        let layer = PackedStreamLayerParams {
            base,
            packed_rows,
            block_cols,
            k_tiles: base.k.div_ceil(block_cols),
            out_blocks: entries.div_ceil(n),
        };
        layer.check_ranges().map_err(|_| BundleError::Invalid)?;
        let count = Self::residue_count(&layer, tau).ok_or(BundleError::Invalid)?;
        let body_len = count.checked_mul(STREAM_Q_BITS as usize).ok_or(BundleError::Invalid)?.div_ceil(8);
        let expected_len = body_len.checked_add(SKETCH_INTEGRITY_BYTES).ok_or(BundleError::Invalid)?;
        if r.0.len() < expected_len {
            return Err(BundleError::Truncated);
        }
        if r.0.len() > expected_len {
            return Err(BundleError::TrailingBytes);
        }
        verify_sketch_body(PACKED_RECORD_INTEGRITY_DOMAIN, bytes)?;
        if encoded_layer_digest != layer.digest() {
            return Err(BundleError::Invalid);
        }
        let flat = Zeroizing::new(unpack_bits(r.take(body_len)?, STREAM_Q_BITS, count).ok_or(BundleError::Invalid)?);
        if flat.iter().any(|&v| v >= Q_STREAM) {
            return Err(BundleError::Invalid);
        }
        let mut it = flat.iter().copied();
        let mut take = |len: usize| -> Vec<u64> { it.by_ref().take(len).collect() };
        let blocks = layer.out_blocks;
        let a1 = (0..blocks).map(|_| take(n)).collect();
        let a2 = (0..blocks).map(|_| take(n)).collect();
        let rho = (0..tau).map(|_| take(packed_rows * base.n_cols)).collect();
        let u = (0..tau).map(|_| take(packed_rows * base.k)).collect();
        let c_rows = (0..packed_rows).map(|_| (0..tau).map(|_| (0..ell).map(|_| take(n)).collect()).collect()).collect();
        let sketch = PackedDirectStreamSketch::new_internal(
            base.params,
            base.layer,
            packed_rows,
            base.k,
            base.n_cols,
            block_cols,
            rho,
            u,
            c_rows,
            retired,
        );
        Self::new(layer, StreamMaskPublic { a1, a2 }, sketch)
    }
}

// ---------------------------------------------------------------------------------------------------------
// 1-Server Zero-Collusion Merkle-Authenticated RAA PIR Sketch Setup
// ---------------------------------------------------------------------------------------------------------

/// Repetition factor `r = 4` of the deterministic public RAA code matching `Hfhss/RaaMvmdSound.lean`.
pub const RAA_REPETITION: usize = 4;

/// Exact bijection on `[0, M)` with precomputed inverse (`inv[fwd[j]] == j`, `fwd[inv[i]] == i`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaaPerm {
    pub fwd: Vec<usize>,
    pub inv: Vec<usize>,
}

impl RaaPerm {
    fn derive(plp_digest: &Digest, len: usize, tag: &[u8]) -> Self {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/stream-reinspire/raa-perm/v1")
            .absorb(plp_digest)
            .absorb(tag)
            .absorb_u64(len as u64);
        let mut st = h.reader();
        let mut fwd: Vec<usize> = (0..len).collect();
        for i in (1..len).rev() {
            let j = st.next_below((i + 1) as u64) as usize;
            fwd.swap(i, j);
        }
        let mut inv = vec![0usize; len];
        for (j, &f) in fwd.iter().enumerate() {
            inv[f] = j;
        }
        Self { fwd, inv }
    }
}

/// Deterministic public Repeat-Accumulate-Accumulate (RAA) linear code over `F_{Q_STREAM}` matching
/// `Hfhss/RaaMvmdSound.lean` (`raaEncode`, `raaAdjoint`, `raa_adjoint_exact`):
///
/// - Encoder `G^T = E_G = Acc ∘ Perm(pi2) ∘ Acc ∘ Perm(pi1) ∘ Rep_4 : F_Q^N -> F_Q^M` (`M = 4 * N`)
/// - Adjoint `G = E_G^T = sumBlocks_4 ∘ Perm(pi1^{-1}) ∘ Acc^T ∘ Perm(pi2^{-1}) ∘ Acc^T : F_Q^M -> F_Q^N`
///
/// Runs in `O(M)` additions and `0` multiplications mod `Q_STREAM`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RaaCode {
    pub n_msg: usize,
    pub repetition: usize,
    pub n_code: usize,
    pub pi1: RaaPerm,
    pub pi2: RaaPerm,
}

impl RaaCode {
    /// Derive the deterministic public RAA code for `plp`'s `total_outputs = packed_rows * n_cols`.
    pub fn derive(plp: &PackedStreamLayerParams) -> Result<Self, StreamError> {
        let n_msg = plp.packed_rows.checked_mul(plp.base.n_cols).ok_or(StreamError::Shape)?;
        let n_code = n_msg.checked_mul(RAA_REPETITION).ok_or(StreamError::Shape)?;
        if n_msg == 0 {
            return Err(StreamError::Shape);
        }
        let d = plp.digest();
        let pi1 = RaaPerm::derive(&d, n_code, b"pi1");
        let pi2 = RaaPerm::derive(&d, n_code, b"pi2");
        Ok(Self { n_msg, repetition: RAA_REPETITION, n_code, pi1, pi2 })
    }

    /// Linear-time RAA encoder `G^T(v) = E_G(v)` (`O(M)` additions, `0` multiplications mod `Q_STREAM`).
    pub fn encode(&self, v: &[u64]) -> Result<Vec<u64>, StreamError> {
        if v.len() != self.n_msg || v.iter().any(|&x| x >= Q_STREAM) {
            return Err(StreamError::Shape);
        }
        let m = self.n_code;
        let r = self.repetition;
        // Stage 1 + 2: `Acc(Perm(pi1)(Rep_r(v)))`.
        let mut c = vec![0u64; m];
        let mut run = 0u64;
        for (dst, &idx1) in c.iter_mut().zip(&self.pi1.fwd) {
            run = addq(run, v[idx1 / r]);
            *dst = run;
        }
        // Stage 3 + 4: `Acc(Perm(pi2)(c))`.
        let mut out = vec![0u64; m];
        let mut run2 = 0u64;
        for (dst, &idx2) in out.iter_mut().zip(&self.pi2.fwd) {
            run2 = addq(run2, c[idx2]);
            *dst = run2;
        }
        Ok(out)
    }

    /// Exact RAA adjoint `G(e) = E_G^T(e)` (`O(M)` additions, `0` multiplications mod `Q_STREAM`),
    /// satisfying `<encode(v), e> == <v, adjoint(e)> mod Q_STREAM` identically.
    pub fn adjoint(&self, e: &[u64]) -> Result<Vec<u64>, StreamError> {
        if e.len() != self.n_code || e.iter().any(|&x| x >= Q_STREAM) {
            return Err(StreamError::Shape);
        }
        let m = self.n_code;
        let r = self.repetition;
        // Suffix sum `Acc^T(e)`.
        let mut s1 = vec![0u64; m];
        let mut run = 0u64;
        for j in (0..m).rev() {
            run = addq(run, e[j]);
            s1[j] = run;
        }
        // `Perm(pi2^{-1})(s1)` followed by `Acc^T`.
        let mut s2 = vec![0u64; m];
        let mut run2 = 0u64;
        for k in (0..m).rev() {
            run2 = addq(run2, s1[self.pi2.inv[k]]);
            s2[k] = run2;
        }
        // `sumBlocks_r(Perm(pi1^{-1})(s2))`.
        let mut out = vec![0u64; self.n_msg];
        for (i, dst) in out.iter_mut().enumerate() {
            let mut sum = 0u64;
            for c in 0..r {
                sum = addq(sum, s2[self.pi1.inv[i * r + c]]);
            }
            *dst = sum;
        }
        Ok(out)
    }

    /// Compute `rho = G e_y = sum_{(j, alpha)} alpha * G[:, j] mod Q_STREAM` for a sparse challenge `e_y`.
    pub fn adjoint_sparse(&self, terms: &[(usize, u64)]) -> Result<Vec<u64>, StreamError> {
        let mut e = vec![0u64; self.n_code];
        for &(j, alpha) in terms {
            if j >= self.n_code || alpha >= Q_STREAM {
                return Err(StreamError::Shape);
            }
            e[j] = addq(e[j], alpha);
        }
        self.adjoint(&e)
    }

    /// The `j`-th column `G[:, j] = adjoint(e_j)` of the RAA probe generator (`len == n_msg`).
    pub fn column(&self, j: usize) -> Result<Vec<u64>, StreamError> {
        if j >= self.n_code {
            return Err(StreamError::Shape);
        }
        self.adjoint_sparse(&[(j, 1)])
    }
}

fn raa_payload_residue_count(plp: &PackedStreamLayerParams) -> Option<usize> {
    let per_row = plp.base.k.checked_add(plp.base.params.ell.checked_mul(plp.base.params.n)?)?;
    plp.packed_rows.checked_mul(per_row)
}

fn raa_payload_byte_len(plp: &PackedStreamLayerParams) -> Option<usize> {
    Some(raa_payload_residue_count(plp)?.checked_mul(STREAM_Q_BITS as usize)?.div_ceil(8))
}

fn raa_merkle_depth(n_code: usize) -> usize {
    n_code.next_power_of_two().max(1).trailing_zeros() as usize
}

fn raa_leaf_hash(plp_digest: &Digest, index: usize, payload_bytes: &[u8]) -> Digest {
    let mut h = Ts::new(ds::LEAF);
    h.absorb(b"dark-pouw/stream-reinspire/raa-sketch-leaf/v1")
        .absorb(plp_digest)
        .absorb_u64(index as u64)
        .absorb_u64(payload_bytes.len() as u64)
        .absorb(payload_bytes);
    h.digest()
}

fn encode_raa_record_payload(
    plp: &PackedStreamLayerParams,
    u: &[u64],
    c_rows: &[Vec<Vec<u64>>],
) -> Result<Vec<u8>, StreamError> {
    let count = raa_payload_residue_count(plp).ok_or(StreamError::Shape)?;
    let mut flat = Vec::with_capacity(count);
    flat.extend_from_slice(u);
    for row in c_rows {
        for cl in row {
            flat.extend_from_slice(cl);
        }
    }
    if flat.len() != count || flat.iter().any(|&v| v >= Q_STREAM) {
        return Err(StreamError::Shape);
    }
    Ok(pack_bits(&flat, STREAM_Q_BITS))
}

fn decode_raa_record_payload(
    plp: &PackedStreamLayerParams,
    payload: &[u8],
) -> Result<(Vec<u64>, Vec<Vec<Vec<u64>>>), StreamError> {
    let expected_len = raa_payload_byte_len(plp).ok_or(StreamError::Shape)?;
    let count = raa_payload_residue_count(plp).ok_or(StreamError::Shape)?;
    if payload.len() != expected_len {
        return Err(StreamError::MerkleMismatch);
    }
    let flat = unpack_bits(payload, STREAM_Q_BITS, count).ok_or(StreamError::MerkleMismatch)?;
    if flat.iter().any(|&v| v >= Q_STREAM) {
        return Err(StreamError::MerkleMismatch);
    }
    let (rows, k, ell, n) = (plp.packed_rows, plp.base.k, plp.base.params.ell, plp.base.params.n);
    let mut it = flat.into_iter();
    let u: Vec<u64> = it.by_ref().take(rows * k).collect();
    let c_rows: Vec<Vec<Vec<u64>>> = (0..rows)
        .map(|_| (0..ell).map(|_| it.by_ref().take(n).collect()).collect())
        .collect();
    Ok((u, c_rows))
}

/// Number of signed 7-bit cells (`[-64, 63]`) needed to store `byte_len` bytes in an `IntWeight` row.
fn pir_cols_for_record_bytes(byte_len: usize) -> Option<usize> {
    Some(byte_len.checked_mul(8)?.div_ceil(7))
}

/// Canonical packing of `bytes` into signed 7-bit `i8` cells in `[-64, 63]` (never `i8::MIN`).
fn pack_7bit_signed(bytes: &[u8]) -> Vec<i8> {
    let n_cells = (bytes.len() * 8).div_ceil(7);
    let mut out = Vec::with_capacity(n_cells);
    let mut bit_pos = 0usize;
    for _ in 0..n_cells {
        let byte_idx = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        let mut v = (bytes[byte_idx] as u16) >> bit_off;
        if bit_off > 1 && byte_idx + 1 < bytes.len() {
            v |= (bytes[byte_idx + 1] as u16) << (8 - bit_off);
        }
        out.push(((v & 0x7F) as i8) - 64);
        bit_pos += 7;
    }
    out
}

/// Strict inverse of [`pack_7bit_signed`]: verifies every cell lies in `[-64, 63]` and trailing padding
/// bits are zero.
fn unpack_7bit_signed(cells: &[i64], byte_len: usize) -> Option<Vec<u8>> {
    let n_cells = pir_cols_for_record_bytes(byte_len)?;
    if cells.len() != n_cells {
        return None;
    }
    let mut out = vec![0u8; byte_len];
    let mut bit_pos = 0usize;
    for &c in cells {
        if !(-64..=63).contains(&c) {
            return None;
        }
        let u = (c + 64) as u16;
        let byte_idx = bit_pos >> 3;
        let bit_off = bit_pos & 7;
        out[byte_idx] |= ((u << bit_off) & 0xFF) as u8;
        if bit_off > 1 {
            let hi = (u >> (8 - bit_off)) as u8;
            if byte_idx + 1 < byte_len {
                out[byte_idx + 1] |= hi;
            } else if hi != 0 {
                return None;
            }
        }
        bit_pos += 7;
    }
    Some(out)
}

/// One public deterministic RAA coded-column record `j in [0..M)`:
/// `(u_j, c_j) = probe_images(plp, W, G[:, j])` bundled with its sibling `MerklePath` to `raa_sketch_root`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct MerkleRaaSketchRecord {
    pub index: usize,
    /// `packed_rows * k` canonical residues `< Q_STREAM`.
    pub u: Vec<u64>,
    /// `c_rows[row_slot][l][coord]`: `packed_rows x ell x ring_n` canonical residues `< Q_STREAM`.
    pub c_rows: Vec<Vec<Vec<u64>>>,
    /// Sibling digests from leaf `index` up to `raa_sketch_root`.
    pub merkle_path: Vec<Digest>,
}

impl MerkleRaaSketchRecord {
    /// Canonical packed payload bytes `(u_j, c_rows_j)` at `STREAM_Q_BITS` bits per residue.
    pub fn payload_bytes(&self, plp: &PackedStreamLayerParams) -> Result<Vec<u8>, StreamError> {
        encode_raa_record_payload(plp, &self.u, &self.c_rows)
    }

    /// Canonical bundled PIR row bytes: `payload_bytes || merkle_path[0] || ... || merkle_path[d - 1]`.
    pub fn encode_record_bytes(&self, plp: &PackedStreamLayerParams) -> Result<Vec<u8>, StreamError> {
        let payload = self.payload_bytes(plp)?;
        let mut out = Vec::with_capacity(payload.len() + self.merkle_path.len() * 32);
        out.extend_from_slice(&payload);
        for sib in &self.merkle_path {
            out.extend_from_slice(sib);
        }
        Ok(out)
    }

    /// Verify this record's `merkle_path` against the pinned 32-byte `raa_sketch_root`.
    pub fn verify_against_root(
        &self,
        plp: &PackedStreamLayerParams,
        raa_sketch_root: &Digest,
        n_code: usize,
    ) -> bool {
        let Ok(payload) = self.payload_bytes(plp) else {
            return false;
        };
        let leaf = raa_leaf_hash(&plp.digest(), self.index, &payload);
        merkle_verify(raa_sketch_root, leaf, self.index, &self.merkle_path, n_code)
    }
}

/// Public deterministic RAA probe-image database committed under one 32-byte `TurboSHAKE256` Merkle
/// root `raa_sketch_root` (pin in `ModelManifest`).
///
/// Record `j in [0..M)` (`M = 4 * packed_rows * n_cols`) holds `(u_j, c_j) = probe_images(plp, W, G[:, j])`
/// bundled with its sibling `MerklePath`. Anyone holding the public weights `W` computes the identical
/// `raa_sketch_root` and table; a zero-weight client fetches `t` secret records from ONE untrusted server
/// via Ring-LWE PIR ([`fetch_raa_sketch_via_single_server_pir`]) with zero non-collusion assumption.
#[derive(Clone, Debug)]
pub struct MerkleRaaSketchDb {
    pub plp: PackedStreamLayerParams,
    pub raa_sketch_root: Digest,
    pub code: RaaCode,
    pub records: Vec<MerkleRaaSketchRecord>,
    pub payload_byte_len: usize,
    pub merkle_depth: usize,
    pub record_byte_len: usize,
}

impl MerkleRaaSketchDb {
    /// Deterministically build `(raa_sketch_root, records)` for `(plp, w)` in ONE `H'_{W, packed}` pass
    /// plus linear-time `O(M)` RAA additions (via `raa_adjoint_exact`: `<v, G[:, j]> == E_G(v)[j]`).
    pub fn build_public(plp: &PackedStreamLayerParams, w: &IntWeight) -> Result<Self, StreamError> {
        let p = &plp.base.params;
        p.validate()?;
        if weight_digest_i8(&w.w, w.k, w.n) != plp.base.w_digest
            || w.k != plp.base.k
            || w.n != plp.base.n_cols
        {
            return Err(StreamError::Weight);
        }
        let code = RaaCode::derive(plp)?;
        let (rows, k, n_cols, ell, n) = (plp.packed_rows, plp.base.k, plp.base.n_cols, p.ell, p.n);
        let total_outputs = code.n_msg;
        let m = code.n_code;

        // Extract `H'_{W, packed}` once (`total_outputs x (ell * n)`).
        let h_prime = extract_packed_h_prime_rows_ntt(p, &plp.base.seed, plp.base.layer, w, rows, plp.block_cols)?;

        // By `raa_adjoint_exact`, for every `(r, i)` and every `j in [0..M)`:
        // `u_j[r * k + i] = <v_{r, i}, G[:, j]> = E_G(v_{r, i})[j]`.
        let u_encoded: Vec<Vec<u64>> = par_map(rows * k, |idx| {
            let r = idx / k;
            let i = idx % k;
            let mut v = vec![0u64; total_outputs];
            let base = r * n_cols;
            let w_row = &w.w[i * n_cols..(i + 1) * n_cols];
            for (dst, &wv) in v[base..base + n_cols].iter_mut().zip(w_row) {
                *dst = res_small(wv as i64);
            }
            code.encode(&v).expect("valid RAA input length")
        });

        // Similarly `c_j[r][l][s] = E_G(h_{r, l, s})[j]` for every `(r, l, s)` and every `j in [0..M)`.
        let ell_n = ell * n;
        let c_encoded: Vec<Vec<u64>> = par_map(rows * ell_n, |idx| {
            let r = idx / ell_n;
            let rem = idx % ell_n;
            let mut v = vec![0u64; total_outputs];
            let base = r * n_cols;
            for col in 0..n_cols {
                v[base + col] = h_prime[base + col][rem];
            }
            code.encode(&v).expect("valid RAA input length")
        });

        let plp_digest = plp.digest();
        let payload_byte_len = raa_payload_byte_len(plp).ok_or(StreamError::Shape)?;
        let merkle_depth = raa_merkle_depth(m);
        let record_byte_len = payload_byte_len
            .checked_add(merkle_depth.checked_mul(32).ok_or(StreamError::Shape)?)
            .ok_or(StreamError::Shape)?;

        let built: Vec<(Vec<u64>, Vec<Vec<Vec<u64>>>, Digest)> = par_map(m, |j| {
            let mut u_j = Vec::with_capacity(rows * k);
            for u_col in &u_encoded {
                u_j.push(u_col[j]);
            }
            let mut c_rows_j = Vec::with_capacity(rows);
            for r in 0..rows {
                let mut row_c = Vec::with_capacity(ell);
                for l in 0..ell {
                    let mut poly = Vec::with_capacity(n);
                    let base = (r * ell + l) * n;
                    for s in 0..n {
                        poly.push(c_encoded[base + s][j]);
                    }
                    row_c.push(poly);
                }
                c_rows_j.push(row_c);
            }
            let payload = encode_raa_record_payload(plp, &u_j, &c_rows_j).expect("canonical payload");
            let leaf = raa_leaf_hash(&plp_digest, j, &payload);
            (u_j, c_rows_j, leaf)
        });

        let leaves: Vec<Digest> = built.iter().map(|(_, _, leaf)| *leaf).collect();
        let tree = Merkle::build(leaves);
        let raa_sketch_root = tree.root();
        let records: Vec<MerkleRaaSketchRecord> = built
            .into_iter()
            .enumerate()
            .map(|(j, (u, c_rows, _))| MerkleRaaSketchRecord {
                index: j,
                u,
                c_rows,
                merkle_path: tree.path(j),
            })
            .collect();

        Ok(Self {
            plp: *plp,
            raa_sketch_root,
            code,
            records,
            payload_byte_len,
            merkle_depth,
            record_byte_len,
        })
    }

    pub fn root(&self) -> Digest {
        self.raa_sketch_root
    }

    pub fn into_root_and_records(self) -> (Digest, Vec<MerkleRaaSketchRecord>) {
        (self.raa_sketch_root, self.records)
    }

    /// Pack all `M` Merkle-authenticated records into an `M x pir_n_cols` signed 7-bit [`IntWeight`]
    /// database ready for 1-server Ring-LWE PIR via [`PackedStreamServerLayer`].
    pub fn to_pir_weight(&self) -> Result<IntWeight, StreamError> {
        let m = self.records.len();
        let pir_n_cols = pir_cols_for_record_bytes(self.record_byte_len).ok_or(StreamError::Shape)?;
        let mut flat = Vec::with_capacity(m.checked_mul(pir_n_cols).ok_or(StreamError::Shape)?);
        for rec in &self.records {
            let bytes = rec.encode_record_bytes(&self.plp)?;
            debug_assert_eq!(bytes.len(), self.record_byte_len);
            flat.extend_from_slice(&pack_7bit_signed(&bytes));
        }
        IntWeight::from_integers(m, pir_n_cols, flat).ok_or(StreamError::Shape)
    }

    /// Build a ready-to-serve 1-server Ring-LWE PIR host ([`SingleServerRaaPirHost`]) over this
    /// Merkle-authenticated RAA database.
    pub fn build_single_server_pir_host(
        &self,
        pir_params: &StreamParams,
        pir_seed: &Digest,
        pir_layer_id: u64,
        pir_packed_rows: usize,
    ) -> Result<SingleServerRaaPirHost, StreamError> {
        let db_weight = self.to_pir_weight()?;
        SingleServerRaaPirHost::from_weight(pir_params, pir_seed, pir_layer_id, db_weight, pir_packed_rows)
    }
}

/// Single untrusted 1-server Ring-LWE PIR server interface for [`fetch_raa_sketch_via_single_server_pir`].
pub trait SingleServerRaaPirOracle {
    /// Public packed PIR layer metadata and `A_1, A_2` mask of the server's record matrix.
    fn pir_layer(&self) -> (&PackedStreamLayerParams, &StreamMaskPublic);
    /// Answer one packed 1-server Ring-LWE PIR query over the server's record matrix.
    fn answer_pir_query(
        &self,
        query: &PackedStreamBatchQuery,
        ksk: &KskUpload,
    ) -> Option<PackedStreamResponse>;
}

/// Concrete in-process 1-server Ring-LWE PIR host backed by [`PackedStreamServerLayer`].
pub struct SingleServerRaaPirHost {
    pub server: PackedStreamServerLayer,
    pub mask: StreamMaskPublic,
    pub db_weight: IntWeight,
}

impl SingleServerRaaPirHost {
    /// Construct a PIR host serving an arbitrary `M x pir_n_cols` [`IntWeight`] (honest DB or forged DB).
    pub fn from_weight(
        pir_params: &StreamParams,
        pir_seed: &Digest,
        pir_layer_id: u64,
        db_weight: IntWeight,
        pir_packed_rows: usize,
    ) -> Result<Self, StreamError> {
        let bc = default_packed_block_cols(pir_params.n, db_weight.k, pir_packed_rows)
            .ok_or(StreamError::Shape)?;
        let (server, mask) =
            PackedStreamServerLayer::setup(pir_params, pir_seed, pir_layer_id, &db_weight, pir_packed_rows, bc)?;
        Ok(Self { server, mask, db_weight })
    }
}

impl SingleServerRaaPirOracle for SingleServerRaaPirHost {
    fn pir_layer(&self) -> (&PackedStreamLayerParams, &StreamMaskPublic) {
        (&self.server.public, &self.mask)
    }

    fn answer_pir_query(
        &self,
        query: &PackedStreamBatchQuery,
        ksk: &KskUpload,
    ) -> Option<PackedStreamResponse> {
        self.server.respond_packed_rows(&self.db_weight, query, ksk).map(|(resp, _, _)| resp)
    }
}

/// Floor on the sparse RAA challenge of one production profile: at least `t_sparse` indices per probe and
/// `tau_probes` probes. The values are `(t, ell)` of `profileEveryday80QStream` and
/// `profileStandard128QStream` in `Hfhss/RaaMvmdSound.lean`, whose soundness theorems take relative code
/// distance `>= 1/4` of the public RAA code as a hypothesis; that distance is not proved there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RaaProfile {
    pub t_sparse: usize,
    pub tau_probes: usize,
}

impl RaaProfile {
    pub const EVERYDAY80: Self = Self { t_sparse: 100, tau_probes: 2 };
    pub const STANDARD128: Self = Self { t_sparse: 108, tau_probes: 3 };

    /// The floor of `p`'s production profile; `None` for a test ring.
    pub fn for_params(p: &StreamParams) -> Option<Self> {
        match p.profile()? {
            StreamReinsPireProfile::Everyday80 => Some(Self::EVERYDAY80),
            StreamReinsPireProfile::Standard128 | StreamReinsPireProfile::Std128L127 => Some(Self::STANDARD128),
        }
    }

    pub fn admits(&self, tau_probes: usize, t_sparse: usize) -> bool {
        tau_probes >= self.tau_probes && t_sparse >= self.t_sparse
    }
}

/// **1-Server Zero-Collusion Merkle-Authenticated RAA PIR Sketch Setup.**
///
/// A zero-weight client holding only public layer metadata `plp` and the pinned 32-byte
/// `pinned_raa_sketch_root` (from `ModelManifest`):
/// 1. Draws `tau_probes` independent secret `t_sparse`-sparse RAA challenges: `t_sparse` distinct secret
///    indices `j_1, ..., j_t in [0..M)` and nonzero weights `alpha_1, ..., alpha_t in F_{Q_STREAM}^*`
///    (matching `Hfhss/RaaMvmdSound.lean`'s exact injective `t`-sparse challenge space).
/// 2. Privately fetches all selected records from **one single untrusted server** using 1-server Ring-LWE
///    PIR ([`PackedStreamServerLayer`]), consuming a brand-new single-use ephemeral PIR `StreamSession`
///    per batch so no PIR secret is ever reused for inference or adaptive retries.
/// 3. Strictly decodes every record and verifies its `MerklePath` against `pinned_raa_sketch_root`
///    (rejecting any `W_tilde = 0`, altered record, wrong index, or corrupted PIR reply with
///    [`StreamError::MerkleMismatch`]).
/// 4. Linearly combines `sum_{s=1}^t alpha_s (u_{j_s}, c_{j_s}) mod Q_STREAM` into a valid
///    [`PackedDirectStreamSketch`] for `rho = G e_y` (`e_y = sum alpha_s e_{j_s}`), bit-identical to
///    `PackedDirectStreamSketch::build_with_probes(plp, w, &rhos)`.
///
/// Production only ([`StreamError::Params`] otherwise): `plp` must carry a production profile,
/// `(tau_probes, t_sparse)` must meet that profile's [`RaaProfile`] floor, and the PIR layer the server
/// proposes must itself be a production ring at least as large as `plp`'s. The PIR ciphertext is all that
/// hides the challenge support from the server, and a party that knows the support forges in its kernel.
pub fn fetch_raa_sketch_via_single_server_pir(
    plp: &PackedStreamLayerParams,
    pinned_raa_sketch_root: &Digest,
    tau_probes: usize,
    t_sparse: usize,
    pir_server: &dyn SingleServerRaaPirOracle,
    entropy: &SeedSource,
) -> Result<PackedDirectStreamSketch, StreamError> {
    let floor = RaaProfile::for_params(&plp.base.params).ok_or(StreamError::Params)?;
    if !floor.admits(tau_probes, t_sparse) {
        return Err(StreamError::Params);
    }
    fetch_raa_sketch_inner(plp, pinned_raa_sketch_root, tau_probes, t_sparse, pir_server, entropy, true)
}

/// [`fetch_raa_sketch_via_single_server_pir`] on test rings and short challenges.
#[cfg(test)]
pub(crate) fn fetch_raa_sketch_insecure_test(
    plp: &PackedStreamLayerParams,
    pinned_raa_sketch_root: &Digest,
    tau_probes: usize,
    t_sparse: usize,
    pir_server: &dyn SingleServerRaaPirOracle,
    entropy: &SeedSource,
) -> Result<PackedDirectStreamSketch, StreamError> {
    fetch_raa_sketch_inner(plp, pinned_raa_sketch_root, tau_probes, t_sparse, pir_server, entropy, false)
}

fn fetch_raa_sketch_inner(
    plp: &PackedStreamLayerParams,
    pinned_raa_sketch_root: &Digest,
    tau_probes: usize,
    t_sparse: usize,
    pir_server: &dyn SingleServerRaaPirOracle,
    entropy: &SeedSource,
    production: bool,
) -> Result<PackedDirectStreamSketch, StreamError> {
    let p = &plp.base.params;
    p.validate()?;
    if tau_probes == 0 || tau_probes > 64 || t_sparse == 0 {
        return Err(StreamError::Shape);
    }
    let code = RaaCode::derive(plp)?;
    let m = code.n_code;
    if t_sparse > m {
        return Err(StreamError::Shape);
    }
    let payload_byte_len = raa_payload_byte_len(plp).ok_or(StreamError::Shape)?;
    let merkle_depth = raa_merkle_depth(m);
    let record_byte_len = payload_byte_len
        .checked_add(merkle_depth.checked_mul(32).ok_or(StreamError::Shape)?)
        .ok_or(StreamError::Shape)?;
    let pir_n_cols = pir_cols_for_record_bytes(record_byte_len).ok_or(StreamError::Shape)?;

    let (pir_plp, pir_mask) = pir_server.pir_layer();
    let pir_p = &pir_plp.base.params;
    if production && (!pir_p.is_production() || pir_p.n < p.n) {
        return Err(StreamError::Params);
    }
    // The server wrote this record: range-check it and re-derive its packed geometry before encrypting under it.
    pir_plp.base.check_ranges()?;
    if pir_plp.base.k != m
        || pir_plp.base.n_cols != pir_n_cols
        || pir_plp.packed_rows == 0
        || pir_plp.block_cols == 0
        || pir_plp.packed_rows.checked_mul(pir_plp.block_cols).is_none_or(|v| v > pir_p.n)
        || pir_plp.base.max_rows != pir_plp.packed_rows
        || pir_plp.k_tiles != pir_plp.base.k.div_ceil(pir_plp.block_cols)
        || pir_plp.packed_rows.checked_mul(pir_plp.base.n_cols).is_none_or(|v| v.div_ceil(pir_p.n) != pir_plp.out_blocks)
    {
        return Err(StreamError::Shape);
    }
    if !pir_mask.is_canonical(pir_p.n, pir_plp.out_blocks)
        || packed_mask_public_digest(
            &pir_plp.base.params,
            &pir_plp.base.seed,
            pir_plp.base.layer,
            pir_plp.packed_rows,
            pir_plp.block_cols,
            &pir_plp.base.w_digest,
            &pir_mask.a1,
            &pir_mask.a2,
        ) != pir_plp.base.mask_digest
    {
        return Err(StreamError::MerkleMismatch);
    }

    // 1. Sample `tau_probes` independent injective `t_sparse`-supports and nonzero weights in `F_Q^*`.
    let plp_digest = plp.digest();
    let challenge_seed = entropy.draw(b"dark-pouw/stream-reinspire/raa-pir-challenge");
    let mut challenge_h = Ts::new(ds::FREIVALDS);
    challenge_h
        .absorb(b"dark-pouw/stream-reinspire/raa-pir-challenge/v1")
        .absorb(&challenge_seed)
        .absorb(&plp_digest)
        .absorb(pinned_raa_sketch_root)
        .absorb_u64(tau_probes as u64)
        .absorb_u64(t_sparse as u64);
    let mut st = challenge_h.reader();

    let mut probe_terms: Vec<Vec<(usize, u64)>> = Vec::with_capacity(tau_probes);
    let mut flat_indices: Vec<usize> = Vec::with_capacity(tau_probes * t_sparse);
    let mut pool: Vec<usize> = (0..m).collect();
    for _ in 0..tau_probes {
        for s in 0..t_sparse {
            let pick = s + st.next_below((m - s) as u64) as usize;
            pool.swap(s, pick);
        }
        let mut terms = Vec::with_capacity(t_sparse);
        for &j in &pool[..t_sparse] {
            let alpha = 1 + st.next_below(Q_STREAM - 1);
            terms.push((j, alpha));
            flat_indices.push(j);
        }
        probe_terms.push(terms);
    }

    // 2. Privately retrieve every selected record via 1-server Ring-LWE PIR in fixed-size batches,
    //    destroying each single-use ephemeral PIR session immediately upon decrypt, and Merkle-verify.
    let mut fetched: Vec<(Vec<u64>, Vec<Vec<Vec<u64>>>)> = Vec::with_capacity(flat_indices.len());
    for (batch_idx, batch) in flat_indices.chunks(pir_plp.packed_rows).enumerate() {
        let active = batch.len();
        let mut x_batch = vec![0i8; active * m];
        for (row_idx, &j) in batch.iter().enumerate() {
            x_batch[row_idx * m + j] = 1;
        }
        let batch_seed_buf = if entropy.is_fixed_for_benchmark() {
            let mut h = Ts::new(ds::SEED);
            h.absorb(b"dark-pouw/stream-reinspire/raa-pir-batch/v1")
                .absorb(&challenge_seed)
                .absorb_u64(batch_idx as u64);
            Some(h.digest())
        } else {
            None
        };
        let batch_entropy = match &batch_seed_buf {
            Some(b) => SeedSource::FixedForBenchmark(b.as_slice()),
            None => SeedSource::OsEntropy,
        };
        let pir_session = StreamSession::new_single(&pir_plp.base.params, &pir_plp.base.seed, &batch_entropy)?;
        let (pir_query, pir_pending) = pir_session.query_packed_rows(pir_plp, &x_batch, active)?;
        let pir_resp = pir_server
            .answer_pir_query(&pir_query, &pir_session.upload()[0])
            .ok_or(StreamError::MerkleMismatch)?;
        let decrypted = pir_session.decrypt_ephemeral_merkle_pir_packed(pir_pending, pir_plp, &pir_resp, pir_mask)?;
        if decrypted.len() != active * pir_n_cols {
            return Err(StreamError::MerkleMismatch);
        }
        for (row_idx, &j) in batch.iter().enumerate() {
            let cells = &decrypted[row_idx * pir_n_cols..(row_idx + 1) * pir_n_cols];
            let record_bytes = unpack_7bit_signed(cells, record_byte_len).ok_or(StreamError::MerkleMismatch)?;
            let (payload_bytes, path_bytes) = record_bytes.split_at(payload_byte_len);
            let mut merkle_path = Vec::with_capacity(merkle_depth);
            for chunk in path_bytes.chunks_exact(32) {
                let dig: Digest = chunk.try_into().map_err(|_| StreamError::MerkleMismatch)?;
                merkle_path.push(dig);
            }
            if merkle_path.len() != merkle_depth {
                return Err(StreamError::MerkleMismatch);
            }
            let leaf = raa_leaf_hash(&plp_digest, j, payload_bytes);
            if !merkle_verify(pinned_raa_sketch_root, leaf, j, &merkle_path, m) {
                return Err(StreamError::MerkleMismatch);
            }
            let (u_j, c_rows_j) =
                decode_raa_record_payload(plp, payload_bytes).map_err(|_| StreamError::MerkleMismatch)?;
            fetched.push((u_j, c_rows_j));
        }
    }

    // 3. Linearly combine verified records: `rho = G e_y`, `u = sum alpha_s u_{j_s}`, `c = sum alpha_s c_{j_s}`.
    let (rows, k, n_cols, ell, n) = (plp.packed_rows, plp.base.k, plp.base.n_cols, p.ell, p.n);
    let mut rho = Vec::with_capacity(tau_probes);
    let mut u = vec![vec![0u64; rows * k]; tau_probes];
    let mut c_rows = vec![vec![vec![vec![0u64; n]; ell]; tau_probes]; rows];

    let mut cursor = 0usize;
    for (p_idx, terms) in probe_terms.iter().enumerate() {
        rho.push(code.adjoint_sparse(terms)?);
        for &(_j, alpha) in terms {
            let (u_j, c_j) = &fetched[cursor];
            cursor += 1;
            for (dst, &val) in u[p_idx].iter_mut().zip(u_j) {
                *dst = addq(*dst, mulq(alpha, val));
            }
            for r in 0..rows {
                for l in 0..ell {
                    for (dst, &val) in c_rows[r][p_idx][l].iter_mut().zip(&c_j[r][l]) {
                        *dst = addq(*dst, mulq(alpha, val));
                    }
                }
            }
        }
    }

    Ok(PackedDirectStreamSketch::new_internal(
        *p,
        plp.base.layer,
        rows,
        k,
        n_cols,
        plp.block_cols,
        rho,
        u,
        c_rows,
        false,
    ))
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
        {
            let gc = combined.probes_inner.read().unwrap();
            let gl = local.probes_inner.read().unwrap();
            assert_eq!((&gc.rho, &gc.u, &gc.c_rows), (&gl.rho, &gl.u, &gl.c_rows));
        }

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
        // The full-body tag rejects bit rot before mask, probe, or window parsing can accept it.
        let body_bytes = (PackedSketchRecord::residue_count(&srv.public, STREAM_SKETCH_TAU).unwrap() * 58).div_ceil(8);
        let mask_at = bytes.len() - SKETCH_INTEGRITY_BYTES - body_bytes;
        let mut flipped = bytes.clone();
        flipped[mask_at + 1] ^= 1;
        assert_eq!(PackedSketchRecord::decode(&flipped).err(), Some(BundleError::Integrity));
        for at in [6, 8, 40, mask_at, bytes.len() - 33, bytes.len() - 1] {
            let mut tampered = bytes.clone();
            tampered[at] ^= 1;
            assert!(PackedSketchRecord::decode(&tampered).is_err(), "single-bit mutation at {at} was accepted");
        }

        // Retire it with a wrong relation. The explicit authenticated flag survives persistence and cannot
        // be flipped back to live without invalidating the record.
        let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x = vec![1i8; 2 * 24];
        let (q, pending) = session.query_packed_rows(&srv.public, &x, 2).unwrap();
        let (mut resp, _, _) = srv.respond_packed_rows(&w, &q, &session.upload()[0]).unwrap();
        resp.b_star[0] = addq(resp.b_star[0], 1);
        assert!(!back.sketch.verify_packed(&srv.public, pending.centered(), &resp.b_star, &session.upload()[0]));
        let retired_bytes = back.encode().unwrap();
        let retired = PackedSketchRecord::decode(&retired_bytes).unwrap();
        assert!(retired.sketch.is_retired());
        assert!(!retired.sketch.verify_packed(&srv.public, pending.centered(), &resp.b_star, &session.upload()[0]));
        assert_eq!(retired.encode().unwrap(), retired_bytes);
        let mut rearmed = retired_bytes;
        rearmed[8] = 0;
        assert_eq!(PackedSketchRecord::decode(&rearmed).err(), Some(BundleError::Integrity));
    }

    #[test]
    fn raa_code_adjoint_exact_and_db_records_match_probe_images() {
        let mut rng = SplitMix64::new(0xAA4A_C0DE);
        let p = StreamParams::insecure_test(64);
        let (k, n_cols, rows) = (16usize, 12usize, 2usize);
        let w = weight(k, n_cols, &mut rng);
        let (srv, _) = PackedStreamServerLayer::setup(&p, &CRS, 11, &w, rows, 16).unwrap();
        let plp = srv.public;

        let code = RaaCode::derive(&plp).unwrap();
        assert_eq!(code.n_msg, rows * n_cols);
        assert_eq!(code.n_code, RAA_REPETITION * rows * n_cols);

        // Exact Lean identity `raa_adjoint_exact`: `<encode(v), e> == <v, adjoint(e)> mod Q_STREAM`.
        let v: Vec<u64> = (0..code.n_msg).map(|_| rng.next_u64() % Q_STREAM).collect();
        let e: Vec<u64> = (0..code.n_code).map(|_| rng.next_u64() % Q_STREAM).collect();
        let ev = code.encode(&v).unwrap();
        let ae = code.adjoint(&e).unwrap();
        assert_eq!(dot_q(&ev, &e), dot_q(&v, &ae), "RAA encode/adjoint inner product must match mod Q_STREAM");

        // Build public Merkle RAA DB and verify sampled records match `probe_images(plp, w, G[:, j])`.
        let db = MerkleRaaSketchDb::build_public(&plp, &w).unwrap();
        assert_eq!(db.records.len(), code.n_code);
        let root = db.root();
        for &j in &[0usize, 1, code.n_code / 2, code.n_code - 1] {
            let rec = &db.records[j];
            assert!(rec.verify_against_root(&plp, &root, code.n_code));
            let col_j = code.column(j).unwrap();
            let direct = PackedDirectStreamSketch::probe_images(&plp, &w, &[col_j]).unwrap();
            assert_eq!(rec.u, direct.u[0], "record {j} u mismatch");
            for r in 0..rows {
                assert_eq!(rec.c_rows[r], direct.c_rows[r][0], "record {j} c_rows[{r}] mismatch");
            }
        }
    }

    #[test]
    fn single_server_merkle_raa_pir_honest_accept_and_tamper_reject() {
        let mut rng = SplitMix64::new(0x1E5E_91A0);
        let p = StreamParams::insecure_test(64);
        let (k, n_cols, rows) = (16usize, 12usize, 2usize);
        let w = weight(k, n_cols, &mut rng);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 17, &w, rows, 16).unwrap();
        let plp = srv.public;

        // Public deterministic build (anyone can reproduce and pin the 32-byte `raa_sketch_root`).
        let db = MerkleRaaSketchDb::build_public(&plp, &w).unwrap();
        let pinned_root = db.root();

        // Single untrusted server hosts the Merkle-authenticated RAA table over 1-server Ring-LWE PIR.
        let pir_params = StreamParams::insecure_test(64);
        let pir_seed: Digest = [0x99; 32];
        let honest_pir = db.build_single_server_pir_host(&pir_params, &pir_seed, 700, 4).unwrap();

        // 1. Honest fetch: zero weights on client, bit-identical to `build_with_probes(plp, w, &[rho])`.
        let entropy = SeedSource::FixedForBenchmark(b"single-server-merkle-pir-honest");
        let fetched = fetch_raa_sketch_insecure_test(&plp, &pinned_root, 1, 6, &honest_pir, &entropy).unwrap();
        let local = PackedDirectStreamSketch::build_with_probes(&plp, &w, fetched.probes_rho().to_vec()).unwrap();
        {
            let gf = fetched.probes_inner.read().unwrap();
            let gl = local.probes_inner.read().unwrap();
            assert_eq!(
                (&gf.rho, &gf.u, &gf.c_rows),
                (&gl.rho, &gl.u, &gl.c_rows),
                "1-server Merkle RAA PIR sketch must be bit-identical to local build_with_probes"
            );
        }

        // Verify fetched sketch accepts honest inference reply and rejects tampered reply with sk_reads == 0.
        let sess = StreamSession::new_single(&p, &CRS, &SeedSource::FixedForBenchmark(b"infer-sess")).unwrap();
        let x: Vec<i8> = (0..rows * k).map(|_| ((rng.next_u64() % 7) as i64 - 3) as i8).collect();
        let (q, pend) = sess.query_packed_rows(&plp, &x, rows).unwrap();
        let (resp, _, _) = srv.respond_packed_rows(&w, &q, &sess.upload()[0]).unwrap();
        let mut bad_resp = resp.clone();
        bad_resp.b_star[2] = addq(bad_resp.b_star[2], 1);
        assert!(!fetched.verify_packed(&plp, pend.centered(), &bad_resp.b_star, &sess.upload()[0]));
        assert_eq!(sess.sk_reads(), 0, "tampered inference reply must read zero secrets");
        assert!(fetched.is_retired());

        let fresh = fetch_raa_sketch_insecure_test(
            &plp,
            &pinned_root,
            1,
            6,
            &honest_pir,
            &SeedSource::FixedForBenchmark(b"single-server-merkle-pir-fresh"),
        )
        .unwrap();
        let y = sess.verify_and_decrypt_packed(pend, &plp, &resp, &mask, &fresh).unwrap();
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        let truth: Vec<i64> = exact_int_gemm(&xi, &w.w, rows, k, n_cols).into_iter().map(|v| v as i64).collect();
        assert_eq!(y, truth);

        // 2. Hostile server attack A (`W_tilde = 0`): all-zero PIR database MUST reject with MerkleMismatch.
        let zero_w = IntWeight::from_integers(
            honest_pir.db_weight.k,
            honest_pir.db_weight.n,
            vec![0i8; honest_pir.db_weight.k * honest_pir.db_weight.n],
        )
        .unwrap();
        let zero_pir = SingleServerRaaPirHost::from_weight(&pir_params, &pir_seed, 701, zero_w, 4).unwrap();
        assert_eq!(
            fetch_raa_sketch_insecure_test(
                &plp,
                &pinned_root,
                1,
                4,
                &zero_pir,
                &SeedSource::FixedForBenchmark(b"attack-zero-db"),
            )
            .err(),
            Some(StreamError::MerkleMismatch)
        );

        // 3. Hostile server attack B (swapped valid records: row `j` stores valid record `(j + 1) % M`):
        //    leaf index binding MUST reject with MerkleMismatch.
        let mut swapped_db = db.clone();
        swapped_db.records.rotate_left(1);
        let swapped_pir = swapped_db.build_single_server_pir_host(&pir_params, &pir_seed, 702, 4).unwrap();
        assert_eq!(
            fetch_raa_sketch_insecure_test(
                &plp,
                &pinned_root,
                1,
                4,
                &swapped_pir,
                &SeedSource::FixedForBenchmark(b"attack-swapped-records"),
            )
            .err(),
            Some(StreamError::MerkleMismatch)
        );

        // 4. Hostile server attack C (1-bit forged payload in every record): MUST reject with MerkleMismatch.
        let mut forged_db = db.clone();
        for rec in &mut forged_db.records {
            rec.u[0] = addq(rec.u[0], 1);
        }
        let forged_pir = forged_db.build_single_server_pir_host(&pir_params, &pir_seed, 703, 4).unwrap();
        assert_eq!(
            fetch_raa_sketch_insecure_test(
                &plp,
                &pinned_root,
                1,
                4,
                &forged_pir,
                &SeedSource::FixedForBenchmark(b"attack-forged-record"),
            )
            .err(),
            Some(StreamError::MerkleMismatch)
        );

        // 5. Hostile server attack D (corrupted PIR `b*` reply shifting plaintext cell 0 by +1 via +Delta):
        //    MUST reject with MerkleMismatch.
        struct TamperReplyOracle<'a>(&'a SingleServerRaaPirHost);
        impl SingleServerRaaPirOracle for TamperReplyOracle<'_> {
            fn pir_layer(&self) -> (&PackedStreamLayerParams, &StreamMaskPublic) {
                self.0.pir_layer()
            }
            fn answer_pir_query(&self, query: &PackedStreamBatchQuery, ksk: &KskUpload) -> Option<PackedStreamResponse> {
                let mut r = self.0.answer_pir_query(query, ksk)?;
                r.b_star[0] = addq(r.b_star[0], self.0.server.public.delta());
                Some(r)
            }
        }
        let tamper_reply = TamperReplyOracle(&honest_pir);
        assert_eq!(
            fetch_raa_sketch_insecure_test(
                &plp,
                &pinned_root,
                1,
                4,
                &tamper_reply,
                &SeedSource::FixedForBenchmark(b"attack-tamper-bstar"),
            )
            .err(),
            Some(StreamError::MerkleMismatch)
        );
    }

    /// R2-1: an all-zero sketch accepts every `b*` (`0 == 0`), and under an all-zero mask the worker then
    /// chooses the decoded integers. Neither such a record nor a partly degenerate one is constructible or
    /// decodable.
    #[test]
    fn vacuous_and_degenerate_records_are_refused() {
        let mut rng = SplitMix64::new(0x0DE6_E4E8);
        let p = StreamParams::insecure_test(64);
        let (k, n_cols, rows, bc) = (24usize, 30usize, 2usize, 32usize);
        let w = weight(k, n_cols, &mut rng);
        let (srv, mask) = PackedStreamServerLayer::setup(&p, &CRS, 8, &w, rows, bc).unwrap();
        let plp = srv.public;
        let build = || PackedDirectStreamSketch::build(&plp, &w, &SeedSource::OsEntropy).unwrap();

        let zero_mask =
            StreamMaskPublic { a1: vec![vec![0u64; p.n]; plp.out_blocks], a2: vec![vec![0u64; p.n]; plp.out_blocks] };
        let mut zero_plp = plp;
        zero_plp.base.mask_digest = packed_mask_public_digest(
            &p, &plp.base.seed, plp.base.layer, plp.packed_rows, plp.block_cols, &plp.base.w_digest, &zero_mask.a1, &zero_mask.a2,
        );
        let zero_sketch = || {
            let sk = build();
            {
                let mut g = sk.probes_inner.write().unwrap();
                g.rho.iter_mut().for_each(|v| v.fill(0));
                g.u.iter_mut().for_each(|v| v.fill(0));
                g.c_rows.iter_mut().flatten().flatten().for_each(|v| v.fill(0));
            }
            sk
        };

        // The attack the refusal closes: the zero sketch passes any reply.
        let session = StreamSession::new_single(&p, &CRS, &SeedSource::OsEntropy).unwrap();
        let x = vec![1i8; rows * k];
        let (_q, pending) = session.query_packed_rows(&zero_plp, &x, rows).unwrap();
        let forged: Vec<u64> = (0..rows * n_cols).map(|_| rng.next_u64() % Q_STREAM).collect();
        let vacuous = zero_sketch();
        assert!(vacuous.is_degenerate());
        assert!(vacuous.verify_packed(&zero_plp, pending.centered(), &forged, &session.upload()[0]));

        assert_eq!(PackedSketchRecord::new(zero_plp, zero_mask.clone(), zero_sketch()).err(), Some(BundleError::Invalid));
        // The same content assembled field by field encodes, and the decoder refuses it.
        let literal = PackedSketchRecord { layer: zero_plp, mask: zero_mask.clone(), sketch: zero_sketch() };
        assert!(literal.is_degenerate());
        assert_eq!(PackedSketchRecord::decode(&literal.encode().unwrap()).err(), Some(BundleError::Invalid));

        // An honest sketch under the zero mask, and each single degenerate field under the honest mask.
        assert_eq!(PackedSketchRecord::new(zero_plp, zero_mask, build()).err(), Some(BundleError::Invalid));
        let sk = build();
        sk.probes_inner.write().unwrap().rho[1][n_cols..2 * n_cols].fill(0);
        assert_eq!(PackedSketchRecord::new(plp, mask.clone(), sk).err(), Some(BundleError::Invalid), "probe 1 blind on row 1");
        let sk = build();
        sk.probes_inner.write().unwrap().u[0][..k].fill(0);
        assert_eq!(PackedSketchRecord::new(plp, mask.clone(), sk).err(), Some(BundleError::Invalid), "zero scan image");
        let sk = build();
        sk.probes_inner.write().unwrap().c_rows[1][0].iter_mut().for_each(|v| v.fill(0));
        assert_eq!(PackedSketchRecord::new(plp, mask.clone(), sk).err(), Some(BundleError::Invalid), "zero packing image");
        let sk = build();
        {
            let mut g = sk.probes_inner.write().unwrap();
            g.rho[1] = g.rho[0].clone();
        }
        assert_eq!(PackedSketchRecord::new(plp, mask.clone(), sk).err(), Some(BundleError::Invalid), "repeated probe");
        // A mask residue `>= q` under a digest computed over it.
        let mut wide = mask.clone();
        wide.a2[0][3] += Q_STREAM;
        let mut wide_plp = plp;
        wide_plp.base.mask_digest = packed_mask_public_digest(
            &p, &plp.base.seed, plp.base.layer, plp.packed_rows, plp.block_cols, &plp.base.w_digest, &wide.a1, &wide.a2,
        );
        assert_eq!(PackedSketchRecord::new(wide_plp, wide, build()).err(), Some(BundleError::Invalid));
        assert!(PackedSketchRecord::new(plp, mask, build()).is_ok());
    }

    /// R2-2 / R2-3: the production fetch refuses a test ring for the layer, a challenge below the profile's
    /// `(t, tau)` floor, and a PIR layer on a non-production ring, all before any query is encrypted.
    #[test]
    fn production_fetch_enforces_profile_floors_and_a_production_pir_ring() {
        struct CountingOracle<'a>(&'a SingleServerRaaPirHost, std::cell::Cell<usize>);
        impl SingleServerRaaPirOracle for CountingOracle<'_> {
            fn pir_layer(&self) -> (&PackedStreamLayerParams, &StreamMaskPublic) {
                self.0.pir_layer()
            }
            fn answer_pir_query(&self, query: &PackedStreamBatchQuery, ksk: &KskUpload) -> Option<PackedStreamResponse> {
                self.1.set(self.1.get() + 1);
                self.0.answer_pir_query(query, ksk)
            }
        }

        let mut rng = SplitMix64::new(0x0F10_0421);
        let root: Digest = [0x6d; 32];
        let entropy = SeedSource::FixedForBenchmark(b"raa-floor");
        let host = SingleServerRaaPirHost::from_weight(&StreamParams::insecure_test(64), &[0x99; 32], 700, weight(8, 8, &mut rng), 2).unwrap();
        let oracle = CountingOracle(&host, std::cell::Cell::new(0));
        let w = weight(16, 16, &mut rng);
        let layer_for = |p: &StreamParams| {
            let bc = default_packed_block_cols(p.n, w.k, 2).unwrap();
            PackedStreamLayerParams::derive(p, &CRS, 21, &w, 2, bc, [0x44; 32]).unwrap()
        };
        let fetch = |plp: &PackedStreamLayerParams, tau: usize, t: usize| {
            fetch_raa_sketch_via_single_server_pir(plp, &root, tau, t, &oracle, &entropy).err()
        };

        assert_eq!(RaaProfile::for_params(&StreamParams::insecure_test(64)), None);
        assert_eq!(fetch(&layer_for(&StreamParams::insecure_test(64)), 2, 100), Some(StreamError::Params), "test ring for the layer");

        let ev80 = layer_for(&StreamReinsPireProfile::Everyday80.params());
        assert_eq!(RaaProfile::for_params(&ev80.base.params), Some(RaaProfile::EVERYDAY80));
        for (tau, t) in [(1, 6), (1, 100), (2, 99), (2, 6)] {
            assert_eq!(fetch(&ev80, tau, t), Some(StreamError::Params), "(tau, t) = ({tau}, {t}) is below the Everyday80 floor");
        }
        let std128 = layer_for(&StreamReinsPireProfile::Standard128.params());
        for (tau, t) in [(2, 108), (3, 107), (2, 100)] {
            assert_eq!(fetch(&std128, tau, t), Some(StreamError::Params), "(tau, t) = ({tau}, {t}) is below the Standard128 floor");
        }
        // At the floor, the server's `insecure_test(64)` PIR ring is what refuses.
        assert_eq!(fetch(&ev80, 2, 100), Some(StreamError::Params), "non-production PIR ring");
        assert_eq!(fetch(&std128, 3, 108), Some(StreamError::Params), "non-production PIR ring");
        assert_eq!(oracle.1.get(), 0, "no challenge index was ever encrypted to the server");
    }
}
