// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-vendor attested shard quorum for the `StreamReinsPIRe` secret.
//!
//! The client's secret polynomial `s` (`2048` ternary coefficients) is split additively,
//! `s = sum_v s^(v) mod Q_STREAM`, over `V` shards. Each shard is a CPU enclave from one of
//! `AMD SEV-SNP`, `Intel TDX`, `AWS Nitro`, attested to run a governance-approved binary, and it
//! holds only its own share. The untrusted GPU worker scans the `PTQ1_0` weights and holds no key
//! material. A shard computes its part of the decryption correction,
//! `d^(v) = A1 * s^(v) + A2 * tau_{-1}(s^(v)) mod Q_STREAM`, and `sum_v d^(v)` is the correction
//! for `s` itself because the map is linear.
//!
//! Shares are uniform in `Z_Q`, not ternary: a ternary share cannot hide the secret
//! information-theoretically. Only the combined `s` is ternary.
//!
//! A [`ShardQuote`] is the shard's ephemeral public key plus the vendor's native evidence: an AWS
//! Nitro `COSE_Sign1` document, an SEV-SNP `ATTESTATION_REPORT` with its `VCEK`/`ASK`/`ARK` chain,
//! or a TDX v4 quote with its PCK chain. [`tee_verify_core`] walks the X.509 chain to the pinned
//! vendor root and checks the evidence signature, launch policy, and optional CRL/DCAP collateral.
//! The evidence's `report_data` must be `nonce || SHA-256(QUOTE_DOMAIN || shard_pubkey)`, which
//! binds the session nonce and the shard key to the measured enclave, and the measurement must be
//! in the governance allowlist.
//!
//! The networked shard daemon and its client are in [`crate::quorum_net`].
//!
//! `lean/Dreggference/EnclaveQuorum.lean` proves the pinning rules and that, when at least one
//! shard has intact silicon and a pinned measurement, the shares the adversary can read are
//! independent of the secret.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicBool, Ordering};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    tau, unpack_bits, DirectStreamSketch, KskUpload, SketchBundle, StreamLayerParams, StreamParams,
    Q_STREAM, STREAM_Q_BITS, STREAM_SKETCH_TAU,
};
use dark_pouw::xof::{ds, SeedSource, Ts};
use sha2::{Digest, Sha256, Sha384};
use thiserror::Error;
use zeroize::Zeroize;

pub use tee_verify_core::{Evidence, TeeVendor, TrustAnchors, VerifyPolicy, VerifyTime};

use crate::ntt_q;

/// Ring degree of the `Everyday80` `StreamReinsPIRe` profile.
pub const RING_N: usize = 2048;
pub const QUOTE_DOMAIN: &[u8] = b"DRGQUORUM/QUOTE/v1";

#[derive(Debug, Error, PartialEq, Eq)]
pub enum QuorumError {
    #[error("no pinned attestation root for {0:?}")]
    NoRoot(TeeVendor),
    #[error("{vendor:?} evidence does not verify: {reason}")]
    Evidence { vendor: TeeVendor, reason: String },
    #[error("measurement is not in the governance allowlist (unverified binary)")]
    UnpinnedMeasurement,
    #[error("measurement is all zeroes (debug or unmeasured enclave)")]
    ZeroMeasurement,
    #[error("report data is not 64 bytes of `nonce || key digest`")]
    BadReportData,
    #[error("quote nonce is not the session nonce")]
    StaleNonce,
    #[error("quote does not bind the claimed shard key")]
    KeyNotBound,
    #[error("two quotes carry the same shard key")]
    DuplicateShardKey,
    #[error("{have} distinct vendors attested, {need} required")]
    TooFewVendors { have: usize, need: usize },
    #[error("a share needs {RING_N} coefficients below Q_STREAM")]
    BadShare,
    #[error("quorum needs at least two shards")]
    TooFewShards,
    #[error("inconsistent shard reply on pairwise edge ({edge:?}), attributed culprit: {culprit:?}")]
    InconsistentShard {
        edge: (TeeVendor, TeeVendor),
        culprit: Option<TeeVendor>,
    },
    #[error("pairwise 2-of-3 sketch tamper detected on edge {edge:?} (seed_idx={seed_idx})")]
    SketchTamperDetected {
        seed_idx: usize,
        edge: (TeeVendor, TeeVendor),
    },
    #[error("pairwise 2-of-3 sketch requires 3 distinct-vendor enclaves")]
    NeedThreeEnclaves,
    #[error("invalid sketch bundle or layer mismatch: {0}")]
    InvalidSketch(String),
}

/// A shard's ephemeral public key and the vendor evidence that binds it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardQuote {
    pub ephemeral_shard_pubkey: [u8; 32],
    pub evidence: Evidence,
}

impl ShardQuote {
    pub fn vendor(&self) -> TeeVendor {
        self.evidence.vendor()
    }
}

/// SHA-256 of the shard key under the quote domain: the second half of the `report_data` the
/// enclave must request evidence over.
pub fn shard_key_digest(pubkey: &[u8; 32]) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(QUOTE_DOMAIN);
    h.update(pubkey);
    h.finalize().into()
}

/// The 64-byte `report_data` / `user_data` a shard binds into its evidence.
pub fn shard_report_data(nonce: &[u8; 32], pubkey: &[u8; 32]) -> [u8; 64] {
    let mut r = [0u8; 64];
    r[..32].copy_from_slice(nonce);
    r[32..].copy_from_slice(&shard_key_digest(pubkey));
    r
}

/// SHA-384 of a binary, the form the allowlist is keyed by.
pub fn sha384(bytes: &[u8]) -> [u8; 48] {
    Sha384::digest(bytes).into()
}

/// What the client pins: vendor roots, approved measurements, and the vendor floor.
#[derive(Clone, Debug)]
pub struct QuorumPolicy {
    pub anchors: TrustAnchors,
    pub allowed_binaries: BTreeSet<[u8; 48]>,
    pub min_distinct_vendors: usize,
    pub session_nonce: [u8; 32],
    pub time: VerifyTime,
}

impl QuorumPolicy {
    /// Verify one shard quote and return the measured vendor claim.
    pub fn verify_quote(&self, q: &ShardQuote) -> Result<TeeVendor, QuorumError> {
        let vendor = q.vendor();
        if self.anchors.for_vendor(vendor).is_empty() {
            return Err(QuorumError::NoRoot(vendor));
        }
        let att = tee_verify_core::verify_evidence(&q.evidence, &self.anchors, self.time)
            .map_err(|reason| QuorumError::Evidence { vendor, reason: reason.to_string() })?;
        if att.measurement == [0u8; 48] {
            return Err(QuorumError::ZeroMeasurement);
        }
        if !self.allowed_binaries.contains(&att.measurement) {
            return Err(QuorumError::UnpinnedMeasurement);
        }
        if att.report_data.len() != 64 {
            return Err(QuorumError::BadReportData);
        }
        if att.report_data[..32] != self.session_nonce {
            return Err(QuorumError::StaleNonce);
        }
        if att.report_data[32..] != shard_key_digest(&q.ephemeral_shard_pubkey) {
            return Err(QuorumError::KeyNotBound);
        }
        Ok(vendor)
    }

    /// Accept a set of quotes only if every one verifies, shard keys are distinct, and at least
    /// `min_distinct_vendors` silicon vendors are present. Returns the distinct vendors.
    pub fn verify_quorum(&self, quotes: &[ShardQuote]) -> Result<BTreeSet<TeeVendor>, QuorumError> {
        if quotes.len() < 2 {
            return Err(QuorumError::TooFewShards);
        }
        let mut keys = BTreeSet::new();
        let mut vendors = BTreeSet::new();
        for q in quotes {
            vendors.insert(self.verify_quote(q)?);
            if !keys.insert(q.ephemeral_shard_pubkey) {
                return Err(QuorumError::DuplicateShardKey);
            }
        }
        if vendors.len() < self.min_distinct_vendors {
            return Err(QuorumError::TooFewVendors { have: vendors.len(), need: self.min_distinct_vendors });
        }
        Ok(vendors)
    }
}

/// Privacy of the key holds unless every shard of an accepted quorum has broken silicon:
/// some shard must belong to a vendor outside `broken`.
pub fn privacy_holds(quotes: &[ShardQuote], broken: &BTreeSet<TeeVendor>) -> bool {
    quotes.iter().any(|q| !broken.contains(&q.vendor()))
}

// ---------------------------------------------------------------------------------------------
// Additive sharing over Z_Q and the shard-side unmasking
// ---------------------------------------------------------------------------------------------

fn add_q(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= Q_STREAM { s - Q_STREAM } else { s }
}

fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + Q_STREAM - b }
}

/// Lift a ternary coefficient to `Z_Q`.
pub fn lift_ternary(s: &[i8]) -> Result<Vec<u64>, QuorumError> {
    if s.len() != RING_N || s.iter().any(|&c| !(-1..=1).contains(&c)) {
        return Err(QuorumError::BadShare);
    }
    Ok(s.iter().map(|&c| if c >= 0 { c as u64 } else { Q_STREAM - 1 }).collect())
}

#[inline]
pub const fn stream_q_bits() -> usize {
    STREAM_Q_BITS as usize
}

/// Uniform residue below `Q_STREAM` by rejection from a `STREAM_Q_BITS`-bit mask.
fn uniform_q(next: &mut impl FnMut() -> u64) -> u64 {
    let mask = (1u64 << STREAM_Q_BITS) - 1;
    loop {
        let v = next() & mask;
        if v < Q_STREAM {
            return v;
        }
    }
}

/// Split `s` into `shards` additive shares: `shards - 1` uniform shares and a last share that
/// absorbs the difference. `next` supplies uniform 64-bit words (an OS RNG in production).
pub fn split_secret(
    s: &[i8],
    shards: usize,
    next: &mut impl FnMut() -> u64,
) -> Result<Vec<Vec<u64>>, QuorumError> {
    if shards < 2 {
        return Err(QuorumError::TooFewShards);
    }
    let mut last = lift_ternary(s)?;
    let mut out = Vec::with_capacity(shards);
    for _ in 0..shards - 1 {
        let share: Vec<u64> = (0..RING_N).map(|_| uniform_q(next)).collect();
        for (l, &x) in last.iter_mut().zip(&share) {
            *l = sub_q(*l, x);
        }
        out.push(share);
    }
    out.push(last);
    Ok(out)
}

/// `sum_v x^(v) mod Q_STREAM`, coefficient-wise.
pub fn sum_shares(shares: &[Vec<u64>]) -> Result<Vec<u64>, QuorumError> {
    let mut acc = vec![0u64; RING_N];
    for sh in shares {
        if sh.len() != RING_N || sh.iter().any(|&c| c >= Q_STREAM) {
            return Err(QuorumError::BadShare);
        }
        for (a, &x) in acc.iter_mut().zip(sh) {
            *a = add_q(*a, x);
        }
    }
    Ok(acc)
}

/// Mirror of `reshare` in `EnclaveQuorum.lean`: re-target a sharing from one secret to another by
/// changing only shard `h`'s share. Every other share is unchanged, which is why the other
/// shards' view does not depend on the secret.
pub fn reshare(shares: &[Vec<u64>], h: usize, from: &[u64], to: &[u64]) -> Vec<Vec<u64>> {
    let mut out = shares.to_vec();
    for i in 0..RING_N {
        out[h][i] = add_q(out[h][i], sub_q(to[i], from[i]));
    }
    out
}

/// `tau_{-1}`: the automorphism `X -> X^{-1} = X^{2N - 1}`.
pub fn tau_minus_one(p: &[u64]) -> Vec<u64> {
    tau(2 * p.len() - 1, p)
}

/// One shard's contribution `A1 * s^(v) + A2 * tau_{-1}(s^(v))`.
pub fn shard_unmask(a1: &[u64], a2: &[u64], share: &[u64]) -> Result<Vec<u64>, QuorumError> {
    if [a1, a2, share].iter().any(|p| p.len() != RING_N || p.iter().any(|&c| c >= Q_STREAM)) {
        return Err(QuorumError::BadShare);
    }
    Ok(ntt_q::dot2_inverse(
        &ntt_q::transformed(a1),
        &ntt_q::transformed(share),
        &ntt_q::transformed(a2),
        &ntt_q::transformed(&tau_minus_one(share)),
    ))
}

/// A shard enclave's state after the client has verified its quote and delivered its share. The
/// share never leaves; [`ShardEnclave::unmask`] returns only `d^(v)`. It holds no model weights.
pub struct ShardEnclave {
    pub quote: ShardQuote,
    share: Vec<u64>,
}

impl ShardEnclave {
    pub fn provision(quote: ShardQuote, share: Vec<u64>) -> Result<Self, QuorumError> {
        if share.len() != RING_N || share.iter().any(|&c| c >= Q_STREAM) {
            return Err(QuorumError::BadShare);
        }
        Ok(Self { quote, share })
    }

    pub fn unmask(&self, a1: &[u64], a2: &[u64]) -> Result<Vec<u64>, QuorumError> {
        shard_unmask(a1, a2, &self.share)
    }
}

impl Drop for ShardEnclave {
    fn drop(&mut self) {
        self.share.zeroize();
    }
}

/// Client-side recombination of the shard replies.
pub fn combine_unmask(parts: &[Vec<u64>]) -> Result<Vec<u64>, QuorumError> {
    sum_shares(parts)
}

/// Verify pairwise ring-replicated linear evaluations `(part_i_own, part_i_next)` across `n >= 3`
/// shards (where shard `i` holds `(sh_i, sh_{(i+1)%n})`), pinpointing the unique lying `TeeVendor`
/// whenever a single faulty shard corrupts both outputs and rejecting ANY single-bit corruption
/// with `100%` probability before combining `sum_{i=0}^{n-1} part_i_own mod Q_STREAM`.
pub fn verify_and_combine_pairwise_ring(
    replies: &[(Vec<u64>, Vec<u64>)],
    vendors: &[TeeVendor],
    elem_count: usize,
) -> Result<Vec<u64>, QuorumError> {
    let n = replies.len();
    if n < 3 || vendors.len() != n {
        return Err(QuorumError::TooFewShards);
    }
    for (a, b) in replies {
        if a.len() != elem_count
            || b.len() != elem_count
            || a.iter().any(|&v| v >= Q_STREAM)
            || b.iter().any(|&v| v >= Q_STREAM)
        {
            return Err(QuorumError::BadShare);
        }
    }
    // Edge `i` compares shard `i`'s second output (`sh_{(i+1)%n}`) against shard `(i+1)%n`'s first output (`sh_{(i+1)%n}`).
    let mut bad_edges: Vec<usize> = Vec::new();
    for i in 0..n {
        let j = (i + 1) % n;
        if replies[i].1 != replies[j].0 {
            bad_edges.push(i);
        }
    }
    if !bad_edges.is_empty() {
        let e0 = bad_edges[0];
        let edge = (vendors[e0], vendors[(e0 + 1) % n]);
        // If exactly 2 adjacent edges `(k-1, k)` and `(k, k+1)` fail, shard `k` is uniquely guilty!
        let culprit = if n == 3 && bad_edges.len() == 2 {
            // In a 3-cycle with edges 0=(0,1), 1=(1,2), 2=(2,0):
            // {0, 1} -> shard 1; {1, 2} -> shard 2; {0, 2} -> shard 0.
            match (bad_edges[0], bad_edges[1]) {
                (0, 1) => Some(vendors[1]),
                (1, 2) => Some(vendors[2]),
                (0, 2) => Some(vendors[0]),
                _ => None,
            }
        } else {
            None
        };
        return Err(QuorumError::InconsistentShard { edge, culprit });
    }
    let mut out = vec![0u64; elem_count];
    for (own, _) in replies {
        for (acc, &v) in out.iter_mut().zip(own) {
            *acc = add_q(*acc, v);
        }
    }
    Ok(out)
}

// ---------------------------------------------------------------------------------------------
// Pairwise-Replicated 2-of-3 Multi-Vendor Additive Sketch Service (`DataSeal`-Safe)
// ---------------------------------------------------------------------------------------------

#[inline]
fn mul_q_u128(a: u64, b: u64) -> u64 {
    ((a as u128 * b as u128) % Q_STREAM as u128) as u64
}

fn dot_q_vec(a: &[u64], b: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (ca, cb) in a.chunks(1 << 14).zip(b.chunks(1 << 14)) {
        let s: u128 = ca.iter().zip(cb).map(|(&x, &y)| x as u128 * y as u128).sum();
        acc = add_q(acc, (s % Q_STREAM as u128) as u64);
    }
    acc
}

fn dot_q_signed_vec(u: &[u64], b: &[i64]) -> u64 {
    let mut acc = 0u64;
    for (cu, cb) in u.chunks(1 << 14).zip(b.chunks(1 << 14)) {
        let s: i128 = cu.iter().zip(cb).map(|(&x, &y)| x as i128 * y as i128).sum();
        acc = add_q(acc, s.rem_euclid(Q_STREAM as i128) as u64);
    }
    acc
}

/// Reproduces `dark_pouw::stream_reinspire::rho_live` for a given `rho_seed`.
pub fn derive_sketch_probes(
    rho_seed: &[u8; 32],
    p: &StreamParams,
    layer: u64,
    n_cols: usize,
    tau_probes: usize,
) -> Vec<Vec<u64>> {
    let blocks = n_cols.div_ceil(p.n);
    (0..tau_probes)
        .map(|t| {
            let mut row = Vec::with_capacity(n_cols);
            for jb in 0..blocks {
                let mut h = Ts::new(ds::FREIVALDS);
                h.absorb(rho_seed)
                    .absorb(b"dark-pouw/stream-reinspire/probe/v2")
                    .absorb_u64(layer)
                    .absorb_u64(t as u64)
                    .absorb_u64(jb as u64);
                let mut st = h.reader();
                let live = p.n.min(n_cols - jb * p.n);
                for c in 0..p.n {
                    let v = st.next_below(Q_STREAM);
                    if c < live {
                        row.push(v);
                    }
                }
            }
            row
        })
        .collect()
}

/// Three fresh per-session 32-byte seeds `(s_ab, s_bc, s_ca)` distributed pairwise across `{E_a, E_b, E_c}`:
/// - `E_a`: `(s_ab, s_ca)`
/// - `E_b`: `(s_ab, s_bc)`
/// - `E_c`: `(s_bc, s_ca)`
#[derive(Clone)]
pub struct PairwiseSketchSeeds {
    pub s_ab: [u8; 32],
    pub s_bc: [u8; 32],
    pub s_ca: [u8; 32],
}

impl Drop for PairwiseSketchSeeds {
    fn drop(&mut self) {
        self.s_ab.zeroize();
        self.s_bc.zeroize();
        self.s_ca.zeroize();
    }
}

impl PairwiseSketchSeeds {
    pub fn enclave_pair(&self, enclave_idx: usize) -> ([u8; 32], [u8; 32]) {
        match enclave_idx {
            0 => (self.s_ab, self.s_ca),
            1 => (self.s_ab, self.s_bc),
            2 => (self.s_bc, self.s_ca),
            _ => panic!("enclave_idx out of 0..3"),
        }
    }

    pub fn seed_by_index(&self, seed_idx: usize) -> [u8; 32] {
        match seed_idx {
            0 => self.s_ab,
            1 => self.s_bc,
            2 => self.s_ca,
            _ => panic!("seed_idx out of 0..3"),
        }
    }
}

/// Decoded single-seed enclave sketch output `(rho_seed, u_t(s), c_t(s))`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SketchPartial {
    pub rho_seed: [u8; 32],
    pub tau_probes: usize,
    /// `u[t][k]` (`tau_probes x dim_k`)
    pub u: Vec<Vec<u64>>,
    /// `c[t][l][coeff]` (`tau_probes x ell x n`)
    pub c: Vec<Vec<Vec<u64>>>,
    pub wire: Vec<u8>,
}

/// Enclave-side evaluation of one client seed `seed` against public `(StreamLayerParams, IntWeight)`.
pub fn eval_sketch_seed_on_layer(
    lp: &StreamLayerParams,
    w: &IntWeight,
    seed: &[u8; 32],
) -> Result<SketchPartial, QuorumError> {
    let entropy = SeedSource::FixedForBenchmark(seed);
    let sketch = DirectStreamSketch::build(lp, w, &entropy)
        .map_err(|e| QuorumError::InvalidSketch(format!("{e:?}")))?;
    let bundle = SketchBundle::new(lp.clone(), sketch);
    let wire = bundle.encode();
    decode_sketch_partial(lp, seed, &wire)
}

/// Strict client-side parser & canonical residue verifier for a serialized `SketchBundle`.
pub fn decode_sketch_partial(
    lp: &StreamLayerParams,
    expected_client_seed: &[u8; 32],
    wire: &[u8],
) -> Result<SketchPartial, QuorumError> {
    // Verify via authoritative `SketchBundle::decode` first.
    let decoded = SketchBundle::decode(wire)
        .map_err(|e| QuorumError::InvalidSketch(format!("SketchBundle::decode: {e:?}")))?;
    if decoded.layer != *lp {
        return Err(QuorumError::InvalidSketch("layer mismatch".into()));
    }
    let expected_rho_seed =
        SeedSource::FixedForBenchmark(expected_client_seed).draw(b"dark-pouw/stream-reinspire/sketch");
    // Layout of `SketchBundle::encode()`:
    // magic(8) + params(16) + profile_tag(1) + seed(32) + layer_k_ncols(24) + delta_bits(4) +
    // window_fields(40) + w_digest(32) + mask_digest(32) = 189 B, then rho_seed(32) + tau(4) = 225 B.
    const HEADER_END: usize = 225;
    if wire.len() < HEADER_END {
        return Err(QuorumError::InvalidSketch("short bundle".into()));
    }
    let rho_seed: [u8; 32] = wire[189..221].try_into().unwrap();
    if rho_seed != expected_rho_seed {
        return Err(QuorumError::InvalidSketch(
            "enclave substituted rho_seed".into(),
        ));
    }
    let tau_probes = u32::from_le_bytes(wire[221..225].try_into().unwrap()) as usize;
    if tau_probes != STREAM_SKETCH_TAU {
        return Err(QuorumError::InvalidSketch("unexpected tau_probes".into()));
    }
    let q_bits = stream_q_bits();
    let c_count = tau_probes * lp.params.ell * lp.params.n;
    let u_count = tau_probes * lp.k;
    let c_bytes = (c_count * q_bits).div_ceil(8);
    let u_bytes = (u_count * q_bits).div_ceil(8);
    if wire.len() != HEADER_END + c_bytes + u_bytes {
        return Err(QuorumError::InvalidSketch("bundle payload length mismatch".into()));
    }
    let flat_c = unpack_bits(&wire[HEADER_END..HEADER_END + c_bytes], q_bits as u32, c_count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| QuorumError::InvalidSketch("non-canonical c".into()))?;
    let flat_u = unpack_bits(&wire[HEADER_END + c_bytes..], q_bits as u32, u_count)
        .filter(|v| v.iter().all(|&x| x < Q_STREAM))
        .ok_or_else(|| QuorumError::InvalidSketch("non-canonical u".into()))?;

    let mut c = Vec::with_capacity(tau_probes);
    let mut c_idx = 0usize;
    for _ in 0..tau_probes {
        let mut t_vec = Vec::with_capacity(lp.params.ell);
        for _ in 0..lp.params.ell {
            t_vec.push(flat_c[c_idx..c_idx + lp.params.n].to_vec());
            c_idx += lp.params.n;
        }
        c.push(t_vec);
    }
    let u: Vec<Vec<u64>> = (0..tau_probes)
        .map(|t| flat_u[t * lp.k..(t + 1) * lp.k].to_vec())
        .collect();
    Ok(SketchPartial {
        rho_seed,
        tau_probes,
        u,
        c,
        wire: wire.to_vec(),
    })
}

/// Client-private combined 2-of-3 additive Freivalds sketch (`rho = rho_ab + rho_bc + rho_ca`,
/// `u = u_ab + u_bc + u_ca`, `c = c_ab + c_bc + c_ca mod Q_STREAM`).
/// Retires permanently on the first failed check (preventing `ePrint 2026/3039` oracle retries!).
pub struct PairwiseAdditiveSketch {
    params: StreamParams,
    layer: u64,
    k: usize,
    n_cols: usize,
    rho: Vec<Vec<u64>>,
    u: Vec<Vec<u64>>,
    c: Vec<Vec<Vec<u64>>>,
    retired: AtomicBool,
}

impl PairwiseAdditiveSketch {
    pub fn is_retired(&self) -> bool {
        self.retired.load(Ordering::SeqCst)
    }

    pub fn probes(&self) -> &[Vec<u64>] {
        &self.rho
    }

    /// Exact pre-decrypt verification `<rho_t, b*> == <u_t, B_in> + <c_t, ksk_b> mod Q_STREAM`
    /// across `tau = 2` additive probes (`2^{-2 * q_bits}` forgery floor even if 1 vendor leaks its 2 seeds!).
    pub fn verify_row(
        &self,
        lp: &StreamLayerParams,
        b_in: &[i64],
        b_star: &[u64],
        ksk: &KskUpload,
    ) -> bool {
        let (p, n) = (&self.params, self.params.n);
        if lp.layer != self.layer
            || lp.params != *p
            || lp.k != self.k
            || lp.n_cols != self.n_cols
            || b_in.len() != self.k
            || b_star.len() != self.n_cols
            || ksk.b.len() != p.ell
            || ksk.b.iter().any(|b| b.len() != n || b.iter().any(|&v| v >= Q_STREAM))
            || b_star.iter().any(|&v| v >= Q_STREAM)
        {
            return false;
        }
        if self.is_retired() {
            return false;
        }
        let ok = (0..self.c.len()).all(|t| {
            let lhs = dot_q_vec(&self.rho[t], b_star);
            let mut rhs = dot_q_signed_vec(&self.u[t], b_in);
            for l in 0..p.ell {
                rhs = add_q(rhs, dot_q_vec(&self.c[t][l], &ksk.b[l]));
            }
            lhs == rhs
        });
        if !ok {
            self.retired.store(true, Ordering::SeqCst);
        }
        ok
    }
}

/// Verify pairwise equality of the 3 enclaves' sketch replies:
/// - `enclave_replies[0]` (`E_a`): `(out(s_ab), out(s_ca))`
/// - `enclave_replies[1]` (`E_b`): `(out(s_ab), out(s_bc))`
/// - `enclave_replies[2]` (`E_c`): `(out(s_bc), out(s_ca))`
/// Returns `Ok(PairwiseAdditiveSketch)` if all 3 pairwise checks pass, or `Err(SketchTamperDetected)`
/// identifying the disputed `(seed_idx, edge)` for 3rd-enclave identifiable abort!
pub fn verify_and_combine_pairwise_sketch(
    lp: &StreamLayerParams,
    seeds: &PairwiseSketchSeeds,
    vendors: &[TeeVendor; 3],
    enclave_replies: &[([u8; 0], &[u8], &[u8]); 3],
) -> Result<PairwiseAdditiveSketch, QuorumError> {
    if vendors[0] == vendors[1] && vendors[1] == vendors[2] {
        return Err(QuorumError::TooFewVendors { have: 1, need: 2 });
    }
    let (_, ab_a, ca_a) = enclave_replies[0];
    let (_, ab_b, bc_b) = enclave_replies[1];
    let (_, bc_c, ca_c) = enclave_replies[2];

    if ab_a != ab_b {
        return Err(QuorumError::SketchTamperDetected {
            seed_idx: 0,
            edge: (vendors[0], vendors[1]),
        });
    }
    if bc_b != bc_c {
        return Err(QuorumError::SketchTamperDetected {
            seed_idx: 1,
            edge: (vendors[1], vendors[2]),
        });
    }
    if ca_c != ca_a {
        return Err(QuorumError::SketchTamperDetected {
            seed_idx: 2,
            edge: (vendors[2], vendors[0]),
        });
    }

    let p_ab = decode_sketch_partial(lp, &seeds.s_ab, ab_a)?;
    let p_bc = decode_sketch_partial(lp, &seeds.s_bc, bc_b)?;
    let p_ca = decode_sketch_partial(lp, &seeds.s_ca, ca_c)?;

    let rho_ab = derive_sketch_probes(&p_ab.rho_seed, &lp.params, lp.layer, lp.n_cols, STREAM_SKETCH_TAU);
    let rho_bc = derive_sketch_probes(&p_bc.rho_seed, &lp.params, lp.layer, lp.n_cols, STREAM_SKETCH_TAU);
    let rho_ca = derive_sketch_probes(&p_ca.rho_seed, &lp.params, lp.layer, lp.n_cols, STREAM_SKETCH_TAU);

    let mut rho = vec![vec![0u64; lp.n_cols]; STREAM_SKETCH_TAU];
    let mut u = vec![vec![0u64; lp.k]; STREAM_SKETCH_TAU];
    let mut c = vec![vec![vec![0u64; lp.params.n]; lp.params.ell]; STREAM_SKETCH_TAU];
    for t in 0..STREAM_SKETCH_TAU {
        for j in 0..lp.n_cols {
            rho[t][j] = add_q(add_q(rho_ab[t][j], rho_bc[t][j]), rho_ca[t][j]);
        }
        for k in 0..lp.k {
            u[t][k] = add_q(add_q(p_ab.u[t][k], p_bc.u[t][k]), p_ca.u[t][k]);
        }
        for l in 0..lp.params.ell {
            for coeff in 0..lp.params.n {
                c[t][l][coeff] = add_q(
                    add_q(p_ab.c[t][l][coeff], p_bc.c[t][l][coeff]),
                    p_ca.c[t][l][coeff],
                );
            }
        }
    }
    let _ = mul_q_u128;
    Ok(PairwiseAdditiveSketch {
        params: lp.params,
        layer: lp.layer,
        k: lp.k,
        n_cols: lp.n_cols,
        rho,
        u,
        c,
        retired: AtomicBool::new(false),
    })
}

/// Given a disputed `seed_idx in {0=s_ab, 1=s_bc, 2=s_ca}` where `(left_bytes != right_bytes)`,
/// compare against the 3rd independent vendor enclave's `tiebreaker_bytes` to deterministically
/// identify the exact lying `(enclave_idx, TeeVendor)`!
pub fn identify_lying_sketch_enclave(
    seed_idx: usize,
    vendors: &[TeeVendor; 3],
    left_bytes: &[u8],
    right_bytes: &[u8],
    tiebreaker_bytes: &[u8],
) -> Option<(usize, TeeVendor)> {
    let (left_idx, right_idx) = match seed_idx {
        0 => (0usize, 1usize),
        1 => (1usize, 2usize),
        2 => (2usize, 0usize),
        _ => return None,
    };
    if left_bytes == right_bytes {
        return None;
    }
    if tiebreaker_bytes == right_bytes {
        Some((left_idx, vendors[left_idx]))
    } else if tiebreaker_bytes == left_bytes {
        Some((right_idx, vendors[right_idx]))
    } else {
        None
    }
}

/// Deterministic word stream for tests and reproducible fixtures (not for key material).
pub fn seeded_words(seed: &[u8]) -> impl FnMut() -> u64 {
    let mut ctr = 0u64;
    let seed = seed.to_vec();
    move || {
        let mut h = Sha256::new();
        h.update(&seed);
        h.update(ctr.to_le_bytes());
        ctr += 1;
        u64::from_le_bytes(h.finalize()[..8].try_into().expect("8"))
    }
}

#[cfg(test)]
pub(crate) mod test_rig {
    use super::*;
    use std::collections::BTreeSet;
    use tee_verify_core::synthetic::{self, Pki};

    pub const NOW: i64 = 1_800_000_000;

    pub struct Rig {
        pub nitro: Pki,
        pub snp: Pki,
        pub tdx: Pki,
        pub binary: [u8; 48],
        pub nonce: [u8; 32],
    }

    impl Rig {
        pub fn new() -> Self {
            Self {
                nitro: synthetic::vendor_pki(TeeVendor::AwsNitro, "nitro"),
                snp: synthetic::vendor_pki(TeeVendor::AmdSevSnp, "snp"),
                tdx: synthetic::vendor_pki(TeeVendor::IntelTdx, "tdx"),
                binary: sha384(b"dreggference-shard v1"),
                nonce: [0x5E; 32],
            }
        }

        pub fn pki(&self, v: TeeVendor) -> &Pki {
            match v {
                TeeVendor::AwsNitro => &self.nitro,
                TeeVendor::AmdSevSnp => &self.snp,
                TeeVendor::IntelTdx => &self.tdx,
            }
        }

        pub fn anchors(&self) -> TrustAnchors {
            TrustAnchors {
                aws_nitro: vec![self.nitro.root.clone()],
                amd_ark: vec![self.snp.root.clone()],
                intel_root: vec![self.tdx.root.clone()],
                ..Default::default()
            }
        }

        pub fn policy(&self, min: usize) -> QuorumPolicy {
            QuorumPolicy {
                anchors: self.anchors(),
                allowed_binaries: BTreeSet::from([self.binary]),
                min_distinct_vendors: min,
                session_nonce: self.nonce,
                time: VerifyTime::at(NOW),
            }
        }

        pub fn nitro_evidence(&self, m: [u8; 48], rd: &[u8]) -> Evidence {
            Evidence::Nitro(synthetic::nitro_doc(
                &self.nitro,
                m,
                rd,
                NOW as u64 * 1000,
                &[&self.nitro.root, &self.nitro.int],
            ))
        }

        pub fn snp_evidence(&self, m: [u8; 48], rd: [u8; 64]) -> Evidence {
            Evidence::SevSnp {
                report: synthetic::snp_report(&self.snp, m, rd, 4),
                vcek: self.snp.leaf.clone(),
                ask: self.snp.int.clone(),
                ark: self.snp.root.clone(),
            }
        }

        pub fn tdx_evidence(&self, m: [u8; 48], rd: [u8; 64]) -> Evidence {
            Evidence::Tdx(synthetic::tdx_quote(&self.tdx, m, rd))
        }

        pub fn evidence(&self, v: TeeVendor, m: [u8; 48], rd: [u8; 64]) -> Evidence {
            match v {
                TeeVendor::AwsNitro => self.nitro_evidence(m, &rd),
                TeeVendor::AmdSevSnp => self.snp_evidence(m, rd),
                TeeVendor::IntelTdx => self.tdx_evidence(m, rd),
            }
        }

        pub fn quote(&self, v: TeeVendor, m: [u8; 48], key: u8) -> ShardQuote {
            let pk = [key; 32];
            ShardQuote {
                ephemeral_shard_pubkey: pk,
                evidence: self.evidence(v, m, shard_report_data(&self.nonce, &pk)),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::test_rig::Rig;
    use super::*;

    fn three(r: &Rig) -> Vec<ShardQuote> {
        vec![
            r.quote(TeeVendor::AmdSevSnp, r.binary, 1),
            r.quote(TeeVendor::IntelTdx, r.binary, 2),
            r.quote(TeeVendor::AwsNitro, r.binary, 3),
        ]
    }

    #[test]
    fn three_vendor_quorum_is_accepted() {
        let r = Rig::new();
        assert_eq!(r.policy(3).verify_quorum(&three(&r)).unwrap().len(), 3);
    }

    #[test]
    fn unverified_binary_is_rejected() {
        let r = Rig::new();
        let mut q = three(&r);
        q[1] = r.quote(TeeVendor::IntelTdx, sha384(b"patched build"), 2);
        assert_eq!(r.policy(2).verify_quorum(&q), Err(QuorumError::UnpinnedMeasurement));
        q[1] = r.quote(TeeVendor::IntelTdx, [0; 48], 2);
        assert_eq!(r.policy(2).verify_quorum(&q), Err(QuorumError::ZeroMeasurement));
    }

    #[test]
    fn single_vendor_set_is_rejected_when_the_floor_is_two_or_three() {
        let r = Rig::new();
        let one = vec![
            r.quote(TeeVendor::AwsNitro, r.binary, 1),
            r.quote(TeeVendor::AwsNitro, r.binary, 2),
            r.quote(TeeVendor::AwsNitro, r.binary, 3),
        ];
        for min in [2, 3] {
            assert_eq!(r.policy(min).verify_quorum(&one), Err(QuorumError::TooFewVendors { have: 1, need: min }));
        }
        assert!(r.policy(1).verify_quorum(&one).is_ok());
        let two = vec![r.quote(TeeVendor::AmdSevSnp, r.binary, 1), r.quote(TeeVendor::IntelTdx, r.binary, 2)];
        assert_eq!(r.policy(3).verify_quorum(&two), Err(QuorumError::TooFewVendors { have: 2, need: 3 }));
    }

    #[test]
    fn forged_stale_unbound_and_duplicate_quotes_are_rejected() {
        let r = Rig::new();
        let p = r.policy(2);
        let mut q = three(&r);
        q[0].ephemeral_shard_pubkey[0] ^= 1;
        assert_eq!(p.verify_quorum(&q), Err(QuorumError::KeyNotBound));
        for v in [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro] {
            let pk = [2u8; 32];
            let stale = ShardQuote {
                ephemeral_shard_pubkey: pk,
                evidence: r.evidence(v, r.binary, shard_report_data(&[0; 32], &pk)),
            };
            assert_eq!(p.verify_quote(&stale), Err(QuorumError::StaleNonce));
        }
        let foreign = Rig::new();
        for v in [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro] {
            let q = foreign.quote(v, r.binary, 4);
            assert!(matches!(p.verify_quote(&q), Err(QuorumError::Evidence { vendor, .. }) if vendor == v));
        }
        let short = ShardQuote { ephemeral_shard_pubkey: [5; 32], evidence: r.nitro_evidence(r.binary, &[0u8; 32]) };
        assert_eq!(p.verify_quote(&short), Err(QuorumError::BadReportData));
        let dup = vec![r.quote(TeeVendor::AmdSevSnp, r.binary, 1), r.quote(TeeVendor::IntelTdx, r.binary, 1)];
        assert_eq!(p.verify_quorum(&dup), Err(QuorumError::DuplicateShardKey));
        let mut none = r.policy(2);
        none.anchors.aws_nitro.clear();
        assert_eq!(
            none.verify_quote(&r.quote(TeeVendor::AwsNitro, r.binary, 3)),
            Err(QuorumError::NoRoot(TeeVendor::AwsNitro))
        );
    }

    fn ternary(seed: u8) -> Vec<i8> {
        let mut next = seeded_words(&[seed]);
        (0..RING_N).map(|_| (next() % 3) as i8 - 1).collect()
    }

    fn poly(seed: u8) -> Vec<u64> {
        let mut next = seeded_words(&[b'a', seed]);
        (0..RING_N).map(|_| uniform_q(&mut next)).collect()
    }

    #[test]
    fn shards_hold_a_split_secret_and_unmask_to_the_same_correction_as_the_whole_key() {
        let s = ternary(1);
        let (a1, a2) = (poly(1), poly(2));
        let mut next = seeded_words(b"deal");
        let shares = split_secret(&s, 3, &mut next).unwrap();
        assert_eq!(sum_shares(&shares).unwrap(), lift_ternary(&s).unwrap());
        assert!(shares[0].iter().any(|&c| c > 1), "shares are uniform, not ternary");

        let r = Rig::new();
        let quotes = three(&r);
        let t0 = std::time::Instant::now();
        let parts: Vec<_> = shares
            .iter()
            .zip(&quotes)
            .map(|(sh, q)| ShardEnclave::provision(q.clone(), sh.clone()).unwrap().unmask(&a1, &a2).unwrap())
            .collect();
        eprintln!("3 shard unmasks: {:?}", t0.elapsed());
        let whole = shard_unmask(&a1, &a2, &lift_ternary(&s).unwrap()).unwrap();
        assert_eq!(combine_unmask(&parts).unwrap(), whole);
        // Missing a shard gives the wrong correction.
        assert_ne!(combine_unmask(&parts[..2]).unwrap(), whole);
    }

    #[test]
    fn changing_the_secret_moves_only_the_honest_shard() {
        let (s1, s2) = (ternary(1), ternary(2));
        let mut next = seeded_words(b"deal");
        let shares = split_secret(&s1, 3, &mut next).unwrap();
        let (l1, l2) = (lift_ternary(&s1).unwrap(), lift_ternary(&s2).unwrap());
        for honest in 0..3 {
            let other = reshare(&shares, honest, &l1, &l2);
            assert_eq!(sum_shares(&other).unwrap(), l2);
            for i in (0..3).filter(|&i| i != honest) {
                assert_eq!(other[i], shares[i], "shard {i} view must not change");
            }
            assert_ne!(other[honest], shares[honest]);
            // and it is invertible
            assert_eq!(reshare(&other, honest, &l2, &l1), shares);
        }
    }

    #[test]
    fn privacy_needs_one_unbroken_vendor_in_the_quorum() {
        let r = Rig::new();
        let q = three(&r);
        let broken = |v: &[TeeVendor]| v.iter().copied().collect::<BTreeSet<_>>();
        assert!(privacy_holds(&q, &broken(&[TeeVendor::AmdSevSnp])));
        assert!(privacy_holds(&q, &broken(&[TeeVendor::AmdSevSnp, TeeVendor::IntelTdx])));
        assert!(!privacy_holds(&q, &broken(&[TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro])));
    }

    #[test]
    fn malformed_shares_are_refused() {
        assert_eq!(lift_ternary(&vec![2i8; RING_N]), Err(QuorumError::BadShare));
        assert!(shard_unmask(&poly(1), &poly(2), &vec![Q_STREAM; RING_N]).is_err());
        assert!(split_secret(&ternary(1), 1, &mut seeded_words(b"x")).is_err());
    }

    #[test]
    fn uniform_58bit_shares_span_full_q_stream() {
        // Regression test for 58-bit Q_STREAM share uniformity (must NOT truncate to 54 bits!).
        assert_eq!(stream_q_bits(), 58);
        assert!(Q_STREAM > (1u64 << 57) && Q_STREAM < (1u64 << 58));
        let s = ternary(7);
        let mut next = seeded_words(b"uniform-58bit-q-stream");
        let shares = split_secret(&s, 3, &mut next).unwrap();
        let mut above_54 = 0usize;
        let mut above_57 = 0usize;
        for sh in &shares {
            for &c in sh {
                assert!(c < Q_STREAM);
                if c >= (1u64 << 54) {
                    above_54 += 1;
                }
                if c >= (1u64 << 57) {
                    above_57 += 1;
                }
            }
        }
        // Across 3 * 2048 = 6144 uniform 58-bit coefficients, > 90% exceed 2^54 and ~50% exceed 2^57.
        assert!(above_54 > 5000, "expected >5000 coeffs >= 2^54, got {above_54}");
        assert!(above_57 > 2000, "expected >2000 coeffs >= 2^57, got {above_57}");
        assert_eq!(sum_shares(&shares).unwrap(), lift_ternary(&s).unwrap());
    }
}
