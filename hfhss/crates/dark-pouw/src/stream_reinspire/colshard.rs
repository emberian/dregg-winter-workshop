// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `(k + r, k)` MDS column sharding of a packed `StreamReinsPIRe` layer across `n = k + r` workers.
//!
//! `W` (`K x N`) is cut into `k` data blocks `W_0 .. W_{k-1}` of `B = ceil(N / k)` columns (the last
//! one zero-padded) and `r` parity blocks `W_{k+j} = sum_i C_{j,i} W_i` with an integer Cauchy matrix
//! `C`. Every `k x k` submatrix of the generator `[I; C]` is invertible mod `Q_STREAM`, so the outputs
//! `Y_s = X W_s` of any `k` shards determine `X W`. A data worker holds `K x B` weights and packs and
//! scans `1 / k` of the layer.
//!
//! # Parity lives in the weights, not in `b*`
//!
//! `Y = B_in W` is linear in `W`; the session mask `M = H'_W ksk_b` is not. The packing chain cuts
//! `F_j = sum_tb a_tb w~_{tb,j}` into gadget digits, so `H'_{W_0 + W_1} != H'_{W_0} + H'_{W_1}` and a
//! combination of data-shard `b*`s is not the `b*` of any weight. A parity worker therefore holds a
//! real weight matrix `W_{k+j}`, runs the unchanged packed protocol on it, and is checked by its own
//! [`PackedDirectStreamSketch`]. The client decodes after per-shard decryption, on exact integers.
//!
//! Parity entries reach `|C_j|_1 * max |w|`, past `i8` for full-range weights (`ColMaxNorm7` columns
//! use all of `[-127, 127]`). A shard is therefore a list of balanced radix-`128` limbs
//! `W_s = sum_l 128^l W_{s,l}` with digits in `[-64, 63]`. Each limb is an ordinary packed layer that
//! answers the same query, and `Y_s = sum_l 128^l Y_{s,l}` is recombined on exact integers. A shard
//! whose entries fit `i8` (every data shard) is its own single limb; a parity shard of a full-range
//! layer costs its worker two limbs.
//!
//! # One query for every shard
//!
//! All limbs are derived in one [`WeightEnvelope`] (the largest column norms over every limb), so they
//! share `Delta`, the activation window, `block_cols`, `k_tiles` and the public `a`-polynomials, which
//! depend on `(seed, layer, packed_rows, block_cols)` only. The client encrypts `x` once and sends the
//! same [`PackedStreamBatchQuery`] and [`KskUpload`] to all `n` workers. Any number of colluding
//! workers holds one RLWE ciphertext and one Galois key, which is what a single worker holds:
//! sharding adds no non-collusion assumption.
//!
//! # Byzantine shards become erasures
//!
//! Every reply is checked against its shard's sketches before any secret is read
//! ([`StreamSession::verify_colshard_reply`]). A shard that times out or fails a sketch is an erasure,
//! and [`StreamSession::decrypt_colshard`] accepts only [`VerifiedShard`]s, so any `k` verified shards
//! decode. Up to `r` faults of any kind are tolerated; unverified RS decoding would correct only
//! `floor(r / 2)` corrupted shards.

use super::*;

/// Largest `n = k + r`. The MDS check evaluates all `C(n, k)` square minors of `C`.
pub const COLSHARD_MAX_SHARDS: usize = 16;

/// Radix of a shard's weight limbs.
pub const COLSHARD_LIMB_RADIX: i64 = 128;

/// Largest number of limbs in one shard.
pub const COLSHARD_MAX_LIMBS: usize = 4;

/// Largest `|C_{j,i}|` accepted; keeps every parity entry well inside `i64`.
const COLSHARD_MAX_COEFF: i64 = 1 << 20;

fn gcd(a: i64, b: i64) -> i64 {
    if b == 0 { a.abs() } else { gcd(b, a % b) }
}

fn res_i64(v: i64) -> u64 {
    res_q(v as i128)
}

/// Gauss-Jordan inverse of a square matrix of residues; `None` if singular mod `Q_STREAM`.
fn inv_mod_q(m: &[Vec<u64>]) -> Option<Vec<Vec<u64>>> {
    let t = m.len();
    let mut flat: Vec<u64> = m.iter().flat_map(|row| row.iter().copied()).collect();
    let inv = hfhss_wire::invert_square_matrix(
        t,
        &mut flat,
        0u64,
        1u64,
        mulq,
        |x, f, y| subq(x, mulq(f, y)),
        |x| powq(x, Q_STREAM - 2),
    )?;
    Some((0..t).map(|i| inv[i * t..(i + 1) * t].to_vec()).collect())
}

/// Balanced radix-128 digits of `v` (`v = sum_l 128^l d_l`, `d_l` in `[-64, 63]`), at least `limbs` of them.
fn limb_digits(mut v: i64, limbs: usize) -> Vec<i8> {
    let mut out = Vec::with_capacity(limbs);
    while out.len() < limbs || v != 0 {
        let d = (v + 64).rem_euclid(COLSHARD_LIMB_RADIX) - 64;
        out.push(d as i8);
        v = (v - d) / COLSHARD_LIMB_RADIX;
    }
    out
}

/// A systematic `(k + r, k)` code over `F_{Q_STREAM}` with a small-integer parity matrix.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColShardCode {
    k: usize,
    /// `r x k` parity coefficients `C_{j,i}`.
    parity: Vec<Vec<i64>>,
}

impl ColShardCode {
    /// Integer Cauchy code: `C_{j,i} = L_j / (x_j - y_i)` with `x_j = j` and `y_i` alternating below
    /// and above the `x`s (`-1, r, -2, r + 1, ...`), each row scaled to coprime integers. For
    /// `(k, r) = (2, 2)` this is `[[2, -1], [1, -2]]`.
    pub fn cauchy(k: usize, r: usize) -> Result<Self, StreamError> {
        if k == 0 || k + r > COLSHARD_MAX_SHARDS {
            return Err(StreamError::Shape);
        }
        let y: Vec<i64> =
            (0..k).map(|i| if i % 2 == 0 { -1 - (i / 2) as i64 } else { r as i64 + (i / 2) as i64 }).collect();
        let parity = (0..r as i64)
            .map(|xj| {
                let den: Vec<i64> = y.iter().map(|&yi| xj - yi).collect();
                let l = den.iter().fold(1i64, |acc, &d| acc / gcd(acc, d) * d.abs());
                let mut row: Vec<i64> = den.iter().map(|&d| l / d).collect();
                let g = row.iter().fold(0i64, |acc, &v| gcd(acc, v));
                row.iter_mut().for_each(|v| *v /= g);
                if row[0] < 0 {
                    row.iter_mut().for_each(|v| *v = -*v);
                }
                row
            })
            .collect();
        Self::from_parity(k, parity)
    }

    /// Any systematic code `[I; C]`, accepted only if every square minor of `C` is nonzero mod
    /// `Q_STREAM` (equivalently: every `k` rows of the generator are independent).
    pub fn from_parity(k: usize, parity: Vec<Vec<i64>>) -> Result<Self, StreamError> {
        let r = parity.len();
        if k == 0
            || k + r > COLSHARD_MAX_SHARDS
            || parity.iter().any(|row| row.len() != k || row.iter().any(|&c| c == 0 || c.abs() > COLSHARD_MAX_COEFF))
        {
            return Err(StreamError::Shape);
        }
        for rows in 1u32..(1u32 << r) {
            let t = rows.count_ones() as usize;
            if t > k {
                continue;
            }
            for cols in 1u32..(1u32 << k) {
                if cols.count_ones() as usize != t {
                    continue;
                }
                let minor: Vec<Vec<u64>> = (0..r)
                    .filter(|j| rows >> j & 1 == 1)
                    .map(|j| (0..k).filter(|i| cols >> i & 1 == 1).map(|i| res_i64(parity[j][i])).collect())
                    .collect();
                if inv_mod_q(&minor).is_none() {
                    return Err(StreamError::Shape);
                }
            }
        }
        Ok(Self { k, parity })
    }

    pub fn k(&self) -> usize {
        self.k
    }

    pub fn r(&self) -> usize {
        self.parity.len()
    }

    pub fn n(&self) -> usize {
        self.k + self.parity.len()
    }

    pub fn parity(&self) -> &[Vec<i64>] {
        &self.parity
    }

    /// Row `s` of the generator: `e_s` for a data shard, `C_{s-k}` for a parity shard.
    pub fn generator_row(&self, s: usize) -> Vec<i64> {
        if s < self.k { (0..self.k).map(|i| i64::from(i == s)).collect() } else { self.parity[s - self.k].clone() }
    }

    /// Columns per shard for an `n_cols`-column layer.
    pub fn shard_cols(&self, n_cols: usize) -> usize {
        n_cols.div_ceil(self.k)
    }

    pub fn digest(&self) -> Digest {
        let mut h = Ts::new(ds::FREIVALDS);
        h.absorb(b"dark-pouw/stream-reinspire/colshard-code/v1").absorb_u64(self.k as u64).absorb_u64(self.r() as u64);
        for &c in self.parity.iter().flatten() {
            h.absorb_u64(c as u64);
        }
        h.digest()
    }

    /// The `n` shards' limb weights (`K x shard_cols` each): data shards, then parity shards. A shard
    /// whose entries fit `i8` is one limb; otherwise it is split into balanced radix-128 limbs.
    pub fn encode_weight(&self, w: &IntWeight) -> Result<Vec<Vec<IntWeight>>, StreamError> {
        if w.k == 0 || w.n == 0 || w.w.len() != w.k * w.n {
            return Err(StreamError::Shape);
        }
        let b = self.shard_cols(w.n);
        let data: Vec<Vec<i8>> = (0..self.k)
            .map(|i| {
                let mut blk = vec![0i8; w.k * b];
                let (lo, hi) = ((i * b).min(w.n), ((i + 1) * b).min(w.n));
                for kk in 0..w.k {
                    blk[kk * b..kk * b + (hi - lo)].copy_from_slice(&w.w[kk * w.n + lo..kk * w.n + hi]);
                }
                blk
            })
            .collect();
        let limb = |s: usize, l: usize, v: Vec<i8>| -> Result<IntWeight, StreamError> {
            let mut iw = IntWeight::from_integers(w.k, b, v).ok_or(StreamError::Shape)?;
            iw.name = format!("{}#shard{s}.{l}", w.name);
            iw.lq = w.lq;
            if s < self.k {
                for (c, cs) in iw.col_scale.iter_mut().enumerate() {
                    *cs = w.col_scale.get(s * b + c).copied().unwrap_or(1.0);
                }
            }
            Ok(iw)
        };
        let mut out = Vec::with_capacity(self.n());
        for (i, blk) in data.iter().enumerate() {
            out.push(vec![limb(i, 0, blk.clone())?]);
        }
        for (j, row) in self.parity.iter().enumerate() {
            let full: Vec<i64> =
                (0..w.k * b).map(|e| row.iter().zip(&data).map(|(&c, d)| c * d[e] as i64).sum()).collect();
            let limbs = if full.iter().all(|v| v.abs() <= i8::MAX as i64) {
                1
            } else {
                full.iter().map(|&v| limb_digits(v, 1).len()).max().unwrap_or(1)
            };
            if limbs > COLSHARD_MAX_LIMBS {
                return Err(StreamError::Weight);
            }
            let mut planes = vec![vec![0i8; w.k * b]; limbs];
            for (e, &v) in full.iter().enumerate() {
                let digits = if limbs == 1 { vec![v as i8] } else { limb_digits(v, limbs) };
                for (plane, d) in planes.iter_mut().zip(digits) {
                    plane[e] = d;
                }
            }
            out.push(planes.into_iter().enumerate().map(|(l, p)| limb(self.k + j, l, p)).collect::<Result<_, _>>()?);
        }
        Ok(out)
    }

    /// The exact `rows x n_cols` product from the outputs `ys = [(shard, Y_shard)]` (`rows x
    /// shard_cols` each, row-major) of at least `k` distinct shards; the first `k` distinct are used.
    /// Every `Y_shard` must be the exact integer product (as decryption inside the window returns).
    pub fn decode(&self, n_cols: usize, rows: usize, ys: &[(usize, Vec<i64>)]) -> Result<Vec<i64>, StreamError> {
        let b = self.shard_cols(n_cols);
        let mut chosen: Vec<&(usize, Vec<i64>)> = Vec::with_capacity(self.k);
        for y in ys {
            if y.0 >= self.n() || y.1.len() != rows * b {
                return Err(StreamError::Shape);
            }
            if chosen.len() < self.k && chosen.iter().all(|c| c.0 != y.0) {
                chosen.push(y);
            }
        }
        if chosen.len() < self.k {
            return Err(StreamError::Shape);
        }
        let g: Vec<Vec<u64>> =
            chosen.iter().map(|(s, _)| self.generator_row(*s).into_iter().map(res_i64).collect()).collect();
        let g_inv = inv_mod_q(&g).ok_or(StreamError::Shape)?;
        let mut out = vec![0i64; rows * n_cols];
        for (i, inv_row) in g_inv.iter().enumerate() {
            let lo = i * b;
            if lo >= n_cols {
                break;
            }
            let width = b.min(n_cols - lo);
            // A data shard that was chosen decodes as itself.
            let unit = inv_row
                .iter()
                .position(|&v| v == 1)
                .filter(|&p| inv_row.iter().enumerate().all(|(j, &v)| j == p || v == 0));
            for r in 0..rows {
                for c in 0..width {
                    let e = r * b + c;
                    out[r * n_cols + lo + c] = match unit {
                        Some(p) => chosen[p].1[e],
                        None => center_q(
                            inv_row.iter().zip(&chosen).fold(0u64, |acc, (&gi, (_, y))| addq(acc, mulq(gi, res_i64(y[e])))),
                        ),
                    };
                }
            }
        }
        Ok(out)
    }
}

/// The public record a client keeps for a column-sharded layer: the code and the layer record of
/// every limb of every shard, plus the record the shared query is encrypted under.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ColShardedLayer {
    pub code: ColShardCode,
    /// Columns of the unsharded layer.
    pub n_cols: usize,
    /// Geometry and window of every limb; `w_digest` and `mask_digest` bind the whole set.
    pub query: PackedStreamLayerParams,
    /// `shards[s][l]`: limb `l` of shard `s`.
    pub shards: Vec<Vec<PackedStreamLayerParams>>,
}

impl ColShardedLayer {
    /// Assemble from the limbs' layer records, refusing limbs that do not share one query geometry and
    /// window, or whose width is not `code.shard_cols(n_cols)`.
    pub fn new(code: ColShardCode, n_cols: usize, shards: Vec<Vec<PackedStreamLayerParams>>) -> Result<Self, StreamError> {
        let b = code.shard_cols(n_cols);
        let first = *shards.first().and_then(|s| s.first()).ok_or(StreamError::Shape)?;
        let same_query = |s: &PackedStreamLayerParams| {
            let (x, y) = (&s.base, &first.base);
            (x.params, x.seed, x.layer, x.k, x.n_cols, x.delta_bits, x.msg_abs_max, x.col_l1_max, x.col_l2sq_max)
                == (y.params, y.seed, y.layer, y.k, y.n_cols, y.delta_bits, y.msg_abs_max, y.col_l1_max, y.col_l2sq_max)
                && (x.max_rows, x.noise_bound) == (y.max_rows, y.noise_bound)
                && (s.packed_rows, s.block_cols, s.k_tiles, s.out_blocks)
                    == (first.packed_rows, first.block_cols, first.k_tiles, first.out_blocks)
        };
        if shards.len() != code.n()
            || first.base.n_cols != b
            || shards.iter().any(|s| s.is_empty() || s.len() > COLSHARD_MAX_LIMBS || !s.iter().all(same_query))
        {
            return Err(StreamError::Shape);
        }
        let mut wd = Ts::new(ds::FREIVALDS);
        wd.absorb(b"dark-pouw/stream-reinspire/colshard-weights/v1").absorb(&code.digest()).absorb_u64(n_cols as u64);
        let mut md = Ts::new(ds::FREIVALDS);
        md.absorb(b"dark-pouw/stream-reinspire/colshard-masks/v1");
        for limbs in &shards {
            wd.absorb_u64(limbs.len() as u64);
            md.absorb_u64(limbs.len() as u64);
            for l in limbs {
                wd.absorb(&l.base.w_digest);
                md.absorb(&l.base.mask_digest);
            }
        }
        let mut query = first;
        query.base.w_digest = wd.digest();
        query.base.mask_digest = md.digest();
        Ok(Self { code, n_cols, query, shards })
    }

    pub fn n(&self) -> usize {
        self.shards.len()
    }

    pub fn limbs(&self, shard: usize) -> usize {
        self.shards.get(shard).map_or(0, Vec::len)
    }
}

/// Worker-side state of a column-sharded layer: one ordinary [`PackedStreamServerLayer`] per limb.
pub struct ColShardedSetup {
    pub layer: ColShardedLayer,
    /// `servers[s][l]`, `masks[s][l]`, `weights[s][l]`: worker `s` holds `weights[s]` only.
    pub servers: Vec<Vec<PackedStreamServerLayer>>,
    pub masks: Vec<Vec<StreamMaskPublic>>,
    pub weights: Vec<Vec<IntWeight>>,
}

impl ColShardedSetup {
    /// Encode `w` under `code` and register every limb in the shared envelope. `block_cols` defaults to
    /// [`default_packed_block_cols`].
    pub fn setup(
        params: &StreamParams,
        seed: &Digest,
        layer: u64,
        w: &IntWeight,
        code: ColShardCode,
        packed_rows: usize,
        block_cols: Option<usize>,
    ) -> Result<Self, StreamError> {
        let weights = code.encode_weight(w)?;
        let env = WeightEnvelope::of(weights.iter().flatten());
        let bc = match block_cols {
            Some(v) => v,
            None => default_packed_block_cols(params.n, w.k, packed_rows).ok_or(StreamError::Shape)?,
        };
        let mut servers = Vec::with_capacity(weights.len());
        let mut masks = Vec::with_capacity(weights.len());
        for limbs in &weights {
            let (mut srv, mut msk) = (Vec::with_capacity(limbs.len()), Vec::with_capacity(limbs.len()));
            for wl in limbs {
                let (s, m) = PackedStreamServerLayer::setup_in_envelope(params, seed, layer, wl, packed_rows, bc, &env)?;
                srv.push(s);
                msk.push(m);
            }
            servers.push(srv);
            masks.push(msk);
        }
        let records = servers.iter().map(|s| s.iter().map(|l| l.public).collect()).collect();
        let layer = ColShardedLayer::new(code, w.n, records)?;
        Ok(Self { layer, servers, masks, weights })
    }

    /// One sketch per limb, each on its own probes derived from `entropy` and the `(shard, limb)` index.
    pub fn build_sketches(&self, entropy: &SeedSource) -> Result<Vec<Vec<PackedDirectStreamSketch>>, StreamError> {
        let base = entropy.draw(b"dark-pouw/stream-reinspire/colshard-sketch");
        self.servers
            .iter()
            .zip(&self.weights)
            .enumerate()
            .map(|(s, (srv, ws))| {
                srv.iter()
                    .zip(ws)
                    .enumerate()
                    .map(|(l, (limb, w))| {
                        let mut h = Ts::new(ds::FREIVALDS);
                        h.absorb(&base).absorb_u64(s as u64).absorb_u64(l as u64);
                        let seed = h.digest();
                        let plp = &limb.public;
                        let total = plp.packed_rows * plp.base.n_cols;
                        let rho = (0..STREAM_SKETCH_TAU)
                            .map(|t| packed_rho_live(&seed, &plp.base.params, plp.base.layer, plp.packed_rows, plp.block_cols, t, total))
                            .collect();
                        PackedDirectStreamSketch::build_with_probes(plp, w, rho)
                    })
                    .collect()
            })
            .collect()
    }
}

/// A shard reply (all its limbs) that passed every public check of its shard. Only these reach
/// [`StreamSession::decrypt_colshard`].
pub struct VerifiedShard<'a> {
    shard: usize,
    /// [`PackedStreamPending::query_binding`] of the query this reply was checked against: the layer
    /// context is the same for every query of a layer, this is not.
    query: Digest,
    resps: Vec<PackedStreamResponse>,
    masks: &'a [StreamMaskPublic],
}

impl VerifiedShard<'_> {
    pub fn shard(&self) -> usize {
        self.shard
    }

    pub fn responses(&self) -> &[PackedStreamResponse] {
        &self.resps
    }
}

/// A shard reply that failed a public check, handed back for evidence.
#[derive(Debug)]
pub struct RejectedShard {
    pub reject: StreamReject,
    pub resps: Vec<PackedStreamResponse>,
}

/// Why a column-sharded projection did not decode.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ColShardError {
    /// Fewer than `k` distinct verified shards. Nothing was decrypted.
    TooFewShards { verified: usize, needed: usize },
    /// The pending query or a verified shard does not belong to this layer.
    Shape,
}

impl StreamSession {
    /// Check shard `shard`'s reply (`resps[l]` for limb `l`) to the shared query `pending` against the
    /// shard's public masks and sketches. Reads no secret; a limb's sketch retires on a relation failure,
    /// and the first failing limb rejects the shard.
    pub fn verify_colshard_reply<'a>(
        &self,
        pending: &PackedStreamPending,
        set: &ColShardedLayer,
        shard: usize,
        resps: Vec<PackedStreamResponse>,
        masks: &'a [StreamMaskPublic],
        sketches: &[PackedDirectStreamSketch],
    ) -> Result<VerifiedShard<'a>, RejectedShard> {
        match self.check_colshard_reply(pending, set, shard, &resps, masks, sketches) {
            Ok(()) => Ok(VerifiedShard { shard, query: pending.query_binding(), resps, masks }),
            Err(reject) => Err(RejectedShard { reject, resps }),
        }
    }

    fn check_colshard_reply(
        &self,
        pending: &PackedStreamPending,
        set: &ColShardedLayer,
        shard: usize,
        resps: &[PackedStreamResponse],
        masks: &[StreamMaskPublic],
        sketches: &[PackedDirectStreamSketch],
    ) -> Result<(), StreamReject> {
        let limbs = set.shards.get(shard).ok_or(StreamReject::Shape)?;
        let q = &set.query;
        if q.check_ranges().is_err()
            || self.rows() == 0
            || q.base.params != self.params
            || pending.layer != q.base.layer
            || pending.packed_rows != q.packed_rows
            || pending.k != q.base.k
            || pending.block_cols != q.block_cols
            || pending.row_offset >= q.packed_rows
            || pending.send_rows == 0
            || pending.send_rows > q.packed_rows - pending.row_offset
            || pending.active_rows == 0
            || pending.active_rows > pending.send_rows
            || pending.context != q.query_context()
            || resps.len() != limbs.len()
            || masks.len() != limbs.len()
            || sketches.len() != limbs.len()
            || resps.iter().any(|resp| {
                resp.packed_rows != pending.send_rows
                    || resp.n_cols != q.base.n_cols
                    || resp.b_star.len() != pending.send_rows * q.base.n_cols
                    || resp.b_star.iter().any(|&v| v >= Q_STREAM)
            })
        {
            return Err(StreamReject::Shape);
        }
        for (plp, mask) in limbs.iter().zip(masks) {
            if !mask.is_canonical(plp.base.params.n, plp.out_blocks)
                || packed_mask_public_digest(
                    &plp.base.params,
                    &plp.base.seed,
                    plp.base.layer,
                    plp.packed_rows,
                    plp.block_cols,
                    &plp.base.w_digest,
                    &mask.a1,
                    &mask.a2,
                ) != plp.base.mask_digest
            {
                return Err(StreamReject::MaskPublic);
            }
        }
        for ((plp, resp), sketch) in limbs.iter().zip(resps).zip(sketches) {
            if !sketch.verify_packed_slice(plp, pending.row_offset, pending.send_rows, &pending.b_packed, &resp.b_star, &self.ksks[0]) {
                return Err(StreamReject::Direct);
            }
        }
        Ok(())
    }

    /// Decrypt `k` verified shards of the shared query and decode the `active_rows x n_cols` product.
    /// The pending query is borrowed, not consumed: [`ColShardError::TooFewShards`] leaves it available for
    /// retry when a late verified shard arrives. A shard verified against another pending of the same layer
    /// is [`ColShardError::Shape`].
    pub fn decrypt_colshard(
        &self,
        pending: &PackedStreamPending,
        set: &ColShardedLayer,
        verified: &[VerifiedShard<'_>],
    ) -> Result<Vec<i64>, ColShardError> {
        let k = set.code.k();
        let query = pending.query_binding();
        if set.query.check_ranges().is_err()
            || pending.context != set.query.query_context()
            || verified.iter().any(|v| v.query != query || set.limbs(v.shard) != v.resps.len())
        {
            return Err(ColShardError::Shape);
        }
        let mut chosen: Vec<&VerifiedShard<'_>> = Vec::with_capacity(k);
        for v in verified {
            if chosen.len() < k && chosen.iter().all(|c| c.shard != v.shard) {
                chosen.push(v);
            }
        }
        if chosen.len() < k {
            let distinct = verified.iter().map(|v| v.shard).collect::<HashSet<_>>().len();
            return Err(ColShardError::TooFewShards { verified: distinct, needed: k });
        }
        let ys: Vec<(usize, Vec<i64>)> = chosen
            .iter()
            .map(|v| {
                let mut y = vec![0i64; pending.active_rows * set.query.base.n_cols];
                for (l, (resp, mask)) in v.resps.iter().zip(v.masks.iter()).enumerate().rev() {
                    let limb = &set.shards[v.shard][l];
                    let yl = self.decrypt_packed_verified(limb, &resp.b_star, mask, pending.row_offset, pending.active_rows);
                    for (acc, d) in y.iter_mut().zip(yl) {
                        *acc = *acc * COLSHARD_LIMB_RADIX + d;
                    }
                }
                (v.shard, y)
            })
            .collect();
        set.code.decode(set.n_cols, pending.active_rows, &ys).map_err(|_| ColShardError::Shape)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use hfhss_benches::SplitMix64;

    const CRS: Digest = [0x5c; 32];

    fn weight(k: usize, n: usize, amp: i64, rng: &mut SplitMix64) -> IntWeight {
        let w: Vec<i8> = (0..k * n).map(|_| ((rng.next_u64() % (2 * amp as u64 + 1)) as i64 - amp) as i8).collect();
        IntWeight::from_integers(k, n, w).expect("weight shape")
    }

    fn clear(x: &[i8], w: &IntWeight, rows: usize) -> Vec<i64> {
        let xi: Vec<i64> = x.iter().map(|&v| v as i64).collect();
        exact_int_gemm(&xi, &w.w, rows, w.k, w.n).into_iter().map(|v| v as i64).collect()
    }

    /// `X W_s` from a shard's limbs.
    fn clear_shard(x: &[i8], limbs: &[IntWeight], rows: usize) -> Vec<i64> {
        let mut y = vec![0i64; rows * limbs[0].n];
        for l in limbs.iter().rev() {
            for (acc, d) in y.iter_mut().zip(clear(x, l, rows)) {
                *acc = *acc * COLSHARD_LIMB_RADIX + d;
            }
        }
        y
    }

    #[test]
    fn cauchy_codes_are_mds_and_small() {
        let c = ColShardCode::cauchy(2, 2).unwrap();
        assert_eq!(c.parity(), &[vec![2, -1], vec![1, -2]]);
        for (k, r) in [(1, 3), (3, 1), (3, 3), (4, 2), (4, 4), (6, 2), (8, 8)] {
            let c = ColShardCode::cauchy(k, r).unwrap();
            assert_eq!((c.k(), c.r(), c.n()), (k, r, k + r));
        }
        assert_eq!(ColShardCode::from_parity(2, vec![vec![1, 1], vec![2, 2]]), Err(StreamError::Shape));
        assert_eq!(ColShardCode::cauchy(9, 8), Err(StreamError::Shape));
        for v in [-8191i64, -127, -65, -64, 0, 63, 64, 381, 8191] {
            let d = limb_digits(v, 1);
            assert!(d.iter().all(|&x| (-64..=63).contains(&x)));
            assert_eq!(d.iter().rev().fold(0i64, |a, &x| a * COLSHARD_LIMB_RADIX + x as i64), v);
        }
    }

    #[test]
    fn every_k_subset_decodes_exactly_including_full_range_limbs() {
        let mut rng = SplitMix64::new(0xC0DE_5A4D);
        let (k_in, n_cols, rows) = (24usize, 37usize, 3usize);
        for amp in [3i64, 127] {
            let w = weight(k_in, n_cols, amp, &mut rng);
            let x: Vec<i8> = (0..rows * k_in).map(|_| ((rng.next_u64() % 31) as i64 - 15) as i8).collect();
            let truth = clear(&x, &w, rows);
            for (k, r) in [(2, 2), (3, 2), (4, 3)] {
                let code = ColShardCode::cauchy(k, r).unwrap();
                let shards = code.encode_weight(&w).unwrap();
                assert!(shards[..k].iter().all(|s| s.len() == 1));
                if amp == 127 {
                    assert!(shards[k..].iter().all(|s| s.len() >= 2), "full-range parity needs limbs");
                }
                let ys: Vec<Vec<i64>> = shards.iter().map(|s| clear_shard(&x, s, rows)).collect();
                for mask in 0u32..(1 << code.n()) {
                    if mask.count_ones() as usize != k {
                        continue;
                    }
                    let pick: Vec<(usize, Vec<i64>)> =
                        (0..code.n()).filter(|s| mask >> s & 1 == 1).map(|s| (s, ys[s].clone())).collect();
                    assert_eq!(code.decode(n_cols, rows, &pick).unwrap(), truth, "amp {amp} (k, r) = ({k}, {r}) {mask:b}");
                }
            }
        }
    }

    fn stall_plus_liar(amp: i64, seed: u64) {
        let mut rng = SplitMix64::new(seed);
        let p = StreamParams::insecure_test(128);
        let (k_in, n_cols, packed_rows) = (32usize, 40usize, 4usize);
        let w = weight(k_in, n_cols, amp, &mut rng);
        let set = ColShardedSetup::setup(&p, &CRS, 9, &w, ColShardCode::cauchy(2, 2).unwrap(), packed_rows, None).unwrap();
        assert_eq!(set.weights[0][0].n, 20);
        let entropy = SeedSource::FixedForBenchmark(b"colshard-e2e");
        let sketches = set.build_sketches(&entropy).unwrap();
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let amp_x = set.layer.query.base.x_abs_max().clamp(1, 15);
        let x: Vec<i8> =
            (0..packed_rows * k_in).map(|_| ((rng.next_u64() % (2 * amp_x as u64 + 1)) as i64 - amp_x) as i8).collect();
        let (query, pending) = session.query_packed_rows(&set.layer.query, &x, packed_rows).unwrap();
        let ksk = &session.upload()[0];

        let mut replies: Vec<Option<Vec<PackedStreamResponse>>> = (0..4)
            .map(|s| {
                set.servers[s]
                    .iter()
                    .zip(&set.weights[s])
                    .map(|(srv, wl)| srv.respond_packed_rows(wl, &query, ksk).map(|(r, _, _)| r))
                    .collect()
            })
            .collect();
        replies[1] = None;
        let liar = replies[3].as_mut().unwrap().last_mut().unwrap();
        liar.b_star[7] = addq(liar.b_star[7], 1);

        let mut verified = Vec::new();
        let mut rejected = Vec::new();
        for (s, resp) in replies.into_iter().enumerate() {
            if let Some(resp) = resp {
                match session.verify_colshard_reply(&pending, &set.layer, s, resp, &set.masks[s], &sketches[s]) {
                    Ok(v) => verified.push(v),
                    Err(e) => rejected.push((s, e.reject)),
                }
            }
        }
        assert_eq!(rejected, vec![(3, StreamReject::Direct)]);
        assert!(sketches[3].last().unwrap().is_retired());
        assert!(sketches[0].iter().chain(&sketches[2]).all(|s| !s.is_retired()));
        assert_eq!(session.sk_reads(), 0);
        assert_eq!(verified.iter().map(VerifiedShard::shard).collect::<Vec<_>>(), vec![0, 2]);

        let limbs_used = set.layer.limbs(0) + set.layer.limbs(2);
        let y = session.decrypt_colshard(&pending, &set.layer, &verified).unwrap();
        assert_eq!(y, clear(&x, &w, packed_rows));
        assert_eq!(session.sk_reads(), limbs_used as u64);
    }

    /// `(k, r) = (2, 2)`: shard 1 stalls, shard 3 returns a corrupted `b*`. The liar fails its sketch with no
    /// secret read, and data shard 0 plus parity shard 2 decode `X W` exactly.
    #[test]
    fn stall_plus_liar_decodes_from_one_data_and_one_parity_shard() {
        stall_plus_liar(7, 0x5EED_C0DE);
    }

    /// The same with full-range `[-127, 127]` weights, so each parity shard is two radix-128 limbs.
    #[test]
    fn stall_plus_liar_with_full_range_weights_and_two_limb_parity() {
        stall_plus_liar(127, 0x5EED_C0DF);
    }

    #[test]
    fn too_few_shards_preserves_pending_for_late_retry() {
        let mut rng = SplitMix64::new(0x5EED_0001);
        let p = StreamParams::insecure_test(64);
        let w = weight(16, 12, 3, &mut rng);
        let set = ColShardedSetup::setup(&p, &CRS, 2, &w, ColShardCode::cauchy(3, 1).unwrap(), 2, None).unwrap();
        let entropy = SeedSource::FixedForBenchmark(b"colshard-short");
        let sketches = set.build_sketches(&entropy).unwrap();
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let x = vec![1i8; 2 * 16];
        let (query, pending) = session.query_packed_rows(&set.layer.query, &x, 2).unwrap();
        let resps: Vec<Vec<PackedStreamResponse>> = (0..2)
            .map(|s| vec![set.servers[s][0].respond_packed_rows(&set.weights[s][0], &query, &session.upload()[0]).unwrap().0])
            .collect();
        let mut verified: Vec<_> = resps
            .into_iter()
            .enumerate()
            .map(|(s, r)| session.verify_colshard_reply(&pending, &set.layer, s, r, &set.masks[s], &sketches[s]).unwrap())
            .collect();
        assert_eq!(
            session.decrypt_colshard(&pending, &set.layer, &verified).unwrap_err(),
            ColShardError::TooFewShards { verified: 2, needed: 3 }
        );
        assert_eq!(session.sk_reads(), 0);

        // TooFewShards is non-consuming: the same pending query accepts a slightly late third shard.
        let late = vec![set.servers[2][0].respond_packed_rows(&set.weights[2][0], &query, &session.upload()[0]).unwrap().0];
        verified.push(session.verify_colshard_reply(&pending, &set.layer, 2, late, &set.masks[2], &sketches[2]).unwrap());
        assert_eq!(session.decrypt_colshard(&pending, &set.layer, &verified).unwrap(), clear(&x, &w, 2));
        assert_eq!(session.sk_reads(), 3);
    }

    /// R2-4: two slices of one session share the layer context. A shard verified against the first slice
    /// must not decrypt under the second: it would be read at the wrong row offset with no rejection.
    #[test]
    fn a_shard_verified_for_one_query_is_refused_for_another_of_the_same_layer() {
        let mut rng = SplitMix64::new(0x5EED_0244);
        let p = StreamParams::insecure_test(128);
        let (k_in, n_cols, packed_rows) = (32usize, 40usize, 4usize);
        let w = weight(k_in, n_cols, 3, &mut rng);
        let set = ColShardedSetup::setup(&p, &CRS, 4, &w, ColShardCode::cauchy(2, 1).unwrap(), packed_rows, None).unwrap();
        let entropy = SeedSource::FixedForBenchmark(b"colshard-cross-query");
        let sketches = set.build_sketches(&entropy).unwrap();
        let session = StreamSession::new_single(&p, &CRS, &entropy).unwrap();
        let ksk = &session.upload()[0];
        let x_a: Vec<i8> = (0..2 * k_in).map(|_| ((rng.next_u64() % 3) as i64 - 1) as i8).collect();
        let x_b: Vec<i8> = (0..2 * k_in).map(|_| ((rng.next_u64() % 3) as i64 - 1) as i8).collect();
        let (query_a, pending_a) = session.query_packed_slice(&set.layer.query, &x_a, 0, 2).unwrap();
        let (_query_b, pending_b) = session.query_packed_slice(&set.layer.query, &x_b, 2, 2).unwrap();
        assert_eq!(pending_a.context(), pending_b.context(), "the layer context cannot tell the two queries apart");

        let mut for_a = Vec::new();
        for s in 0..2 {
            let resps: Vec<PackedStreamResponse> = set.servers[s]
                .iter()
                .zip(&set.weights[s])
                .map(|(srv, wl)| {
                    let pre = srv.prestage_mask(wl, ksk).unwrap();
                    srv.apply_prestaged_scan_slice(wl, &query_a, &pre, 0).unwrap().0
                })
                .collect();
            match session.verify_colshard_reply(&pending_a, &set.layer, s, resps, &set.masks[s], &sketches[s]) {
                Ok(v) => for_a.push(v),
                Err(e) => panic!("honest shard {s} rejected: {:?}", e.reject),
            }
        }
        assert_eq!(session.sk_reads(), 0);

        assert_eq!(session.decrypt_colshard(&pending_b, &set.layer, &for_a).unwrap_err(), ColShardError::Shape);
        assert_eq!(session.sk_reads(), 0, "refused before any secret read");
        assert_eq!(session.decrypt_colshard(&pending_a, &set.layer, &for_a).unwrap(), clear(&x_a, &w, 2));
    }
}
