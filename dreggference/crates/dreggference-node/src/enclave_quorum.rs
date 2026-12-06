// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-vendor attested shard quorum for the `StreamReinsPIRe` secret.
//!
//! The client's secret polynomial `s` (`2048` ternary coefficients) is split additively,
//! `s = sum_v s^(v) mod Q_STREAM`, over `V` shards. With `V >= 3` the shares are ring-replicated:
//! shard `i` holds `(s^(i), s^(i+1 mod V))`, so for `V = 3` any two shards hold every share and the
//! quorum decrypts with one shard down, while no single shard holds all three. Each copy carries a
//! one-time MAC tag ([`ShareMacKey`]) that lets the client tell which of two disagreeing copies is
//! wrong ([`resolve_replicated`]). Each shard is a CPU enclave from one of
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
//! `lean/Dreggference/EnclaveQuorum.lean` proves the pinning rules and, for one share per shard,
//! that when at least one shard has intact silicon and a pinned measurement the shares the
//! adversary can read are independent of the secret. Under ring replication the same argument
//! needs one share whose two holders are intact ([`privacy_holds`]).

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
    #[error("share {share} has no live holder with a verified reply")]
    ShareUnavailable { share: usize },
    #[error("two copies of share {share} both pass the MAC but differ")]
    ConflictingVerifiedShares { share: usize },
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

/// Privacy of the key holds unless the shards with broken silicon together hold every share.
/// With the plain additive split (two shards) that takes every shard. With the ring-replicated
/// split provisioned for `n >= 3` (shard `i` holds shares `i` and `i + 1`) some share must have
/// both holders intact: for `n = 3`, two broken vendors already see the whole secret. That is the
/// price of decrypting with one shard down; three parties cannot have both.
pub fn privacy_holds(quotes: &[ShardQuote], broken: &BTreeSet<TeeVendor>) -> bool {
    let n = quotes.len();
    let intact = |i: usize| !broken.contains(&quotes[i].vendor());
    if n >= 3 {
        (0..n).any(|j| ring_holders(j, n).iter().all(|&(i, _)| intact(i)))
    } else {
        (0..n).any(intact)
    }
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

// ---------------------------------------------------------------------------------------------
// Ring-replicated 2-of-3 sharing: shard `i` holds shares `(i, i + 1 mod n)`
// ---------------------------------------------------------------------------------------------

/// The two `(shard, slot)` positions that hold share `j` when shard `i` holds shares
/// `(i, i + 1 mod n)` in slots `(0, 1)`.
pub fn ring_holders(j: usize, n: usize) -> [(usize, usize); 2] {
    [(j, 0), ((j + n - 1) % n, 1)]
}

/// Whether the shards in `live` still hold every share of a ring of `n`.
pub fn ring_covered(n: usize, live: impl Fn(usize) -> bool) -> bool {
    (0..n).all(|j| ring_holders(j, n).iter().any(|&(i, _)| live(i)))
}

const MAC_BETA_DOMAIN: &[u8] = b"DRGQUORUM/SHARE-MAC/beta/v1";

/// Client-held one-time MAC key over the replicated shares of one session.
///
/// Both holders of share `s_j` also hold the tag share `t_j = alpha_j * s_j + beta_j`. Every
/// shard operation `L` is `Z_Q`-linear, so an honest holder's replies satisfy
/// `L(t_j) = alpha_j * L(s_j) + L(beta_j)`. `beta_j` is uniform, so `t_j` is independent of
/// `alpha_j` and of `s`; a holder that shifts `L(s_j)` by `e != 0` must shift its tag by
/// `alpha_j * e`, which it guesses with probability `1 / (Q - 1)`. The client keeps `alpha` and a
/// seed for `beta`, nothing about `s`.
pub struct ShareMacKey {
    alpha: Vec<u64>,
    beta_seed: [u8; 32],
}

impl Drop for ShareMacKey {
    fn drop(&mut self) {
        self.alpha.zeroize();
        self.beta_seed.zeroize();
    }
}

impl ShareMacKey {
    pub fn generate(shares: usize, next: &mut impl FnMut() -> u64) -> Self {
        let alpha = (0..shares)
            .map(|_| loop {
                let a = uniform_q(next);
                if a != 0 {
                    break a;
                }
            })
            .collect();
        let mut beta_seed = [0u8; 32];
        for chunk in beta_seed.chunks_exact_mut(8) {
            chunk.copy_from_slice(&next().to_le_bytes());
        }
        Self { alpha, beta_seed }
    }

    pub fn shares(&self) -> usize {
        self.alpha.len()
    }

    pub fn alpha(&self, j: usize) -> u64 {
        self.alpha[j]
    }

    /// `beta_{j,row}`: `RING_N` uniform residues from SHA-256 in counter mode under the secret seed.
    pub fn beta(&self, j: usize, row: usize) -> Vec<u64> {
        let mut ctr = 0u64;
        let mut buf = [0u64; 4];
        let mut have = 0usize;
        let mut next = || {
            if have == 0 {
                let mut h = Sha256::new();
                h.update(MAC_BETA_DOMAIN);
                h.update(self.beta_seed);
                h.update((j as u64).to_le_bytes());
                h.update((row as u64).to_le_bytes());
                h.update(ctr.to_le_bytes());
                ctr += 1;
                let d = h.finalize();
                for (w, c) in buf.iter_mut().zip(d.chunks_exact(8)) {
                    *w = u64::from_le_bytes(c.try_into().expect("8"));
                }
                have = 4;
            }
            have -= 1;
            buf[have]
        };
        (0..RING_N).map(|_| uniform_q(&mut next)).collect()
    }

    /// The tag share `alpha_j * share + beta_{j,row}` the holders of share `j` receive.
    pub fn tag_share(&self, j: usize, row: usize, share: &[u64]) -> Vec<u64> {
        let a = self.alpha[j];
        share
            .iter()
            .zip(self.beta(j, row))
            .map(|(&s, b)| add_q(mul_q_u128(a, s), b))
            .collect()
    }

    /// `tag == alpha_j * value + beta_image` coefficient-wise, where `beta_image = L(beta_j)`.
    pub fn verifies(&self, j: usize, value: &[u64], beta_image: &[u64], tag: &[u64]) -> bool {
        let a = self.alpha[j];
        value.len() == tag.len()
            && value.len() == beta_image.len()
            && value
                .iter()
                .zip(beta_image)
                .zip(tag)
                .all(|((&v, &b), &t)| add_q(mul_q_u128(a, v), b) == t)
    }
}

/// How a shard failed one replicated operation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShardFaultKind {
    /// No well-formed reply before the deadline.
    Silent,
    /// A contribution to `share` that fails its MAC, or contradicts a MAC-verified copy.
    Lied { share: usize },
}

/// The combined value of one replicated linear operation and every shard fault it exposed.
#[derive(Debug)]
pub struct Resolution {
    pub combined: Result<Vec<u64>, QuorumError>,
    pub faults: Vec<(usize, ShardFaultKind)>,
}

/// Combine one ring-replicated linear operation `L` over shares `s_0 .. s_{n-1}`.
///
/// `vals[i]` is shard `i`'s reply `(L(s_i), L(s_{i+1}))`, or `None` if it gave none. A share whose
/// two live copies agree, neither from a shard already caught, is taken as is: with at most one
/// faulty shard, agreement implies correctness. Every other share (one live copy, or two that
/// disagree) is checked against its MAC: `fetch_tag(i, slot)` returns shard `i`'s `L(t_j)` for
/// that slot and `beta_image(j)` is `L(beta_j)`. A copy that fails, or that differs from a
/// verified copy, convicts its shard. A share with no verified copy fails the operation, so a
/// lying shard can stall it only when another shard is already down, and can never make it
/// return a wrong sum.
pub fn resolve_replicated(
    vals: &[Option<[Vec<u64>; 2]>],
    count: usize,
    mac: &ShareMacKey,
    mut beta_image: impl FnMut(usize) -> Vec<u64>,
    mut fetch_tag: impl FnMut(usize, usize) -> Option<Vec<u64>>,
) -> Resolution {
    let n = vals.len();
    let mut faults: Vec<(usize, ShardFaultKind)> = Vec::new();
    let mut caught = BTreeSet::new();
    let mut out = vec![0u64; count];
    if n < 3 || mac.shares() != n {
        return Resolution { combined: Err(QuorumError::NeedThreeEnclaves), faults };
    }
    for j in 0..n {
        let cands: Vec<(usize, usize, &[u64])> = ring_holders(j, n)
            .into_iter()
            .filter_map(|(i, slot)| vals[i].as_ref().map(|v| (i, slot, v[slot].as_slice())))
            .filter(|(_, _, v)| v.len() == count)
            .collect();
        let agreed = match cands.as_slice() {
            [a, b] if a.2 == b.2 && !caught.contains(&a.0) && !caught.contains(&b.0) => Some(a.2),
            _ => None,
        };
        let chosen = match agreed {
            Some(v) => v,
            None => {
                if cands.is_empty() {
                    return Resolution { combined: Err(QuorumError::ShareUnavailable { share: j }), faults };
                }
                let image = beta_image(j);
                let mut verified: Option<&[u64]> = None;
                for &(i, slot, v) in &cands {
                    match fetch_tag(i, slot) {
                        Some(tag) if mac.verifies(j, v, &image, &tag) => {
                            if verified.is_some_and(|w| w != v) {
                                return Resolution {
                                    combined: Err(QuorumError::ConflictingVerifiedShares { share: j }),
                                    faults,
                                };
                            }
                            verified = Some(v);
                        }
                        Some(_) => {
                            if caught.insert(i) {
                                faults.push((i, ShardFaultKind::Lied { share: j }));
                            }
                        }
                        None => {
                            if caught.insert(i) {
                                faults.push((i, ShardFaultKind::Silent));
                            }
                        }
                    }
                }
                let Some(v) = verified else {
                    return Resolution { combined: Err(QuorumError::ShareUnavailable { share: j }), faults };
                };
                for &(i, _, w) in &cands {
                    if w != v && caught.insert(i) {
                        faults.push((i, ShardFaultKind::Lied { share: j }));
                    }
                }
                v
            }
        };
        for (acc, &x) in out.iter_mut().zip(chosen) {
            *acc = add_q(*acc, x);
        }
    }
    Resolution { combined: Ok(out), faults }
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

/// The `(enclave, slot)` positions holding sketch seed `j` (`0 = s_ab, 1 = s_bc, 2 = s_ca`) in the
/// [`PairwiseSketchSeeds::enclave_pair`] layout.
pub fn sketch_seed_holders(j: usize) -> [(usize, usize); 2] {
    match j {
        0 => [(0, 0), (1, 0)],
        1 => [(1, 1), (2, 0)],
        _ => [(2, 1), (0, 1)],
    }
}

/// Combine the enclaves' sketch replies, `replies[i] = Some((out(first seed), out(second seed)))`
/// for enclave `E_i` in the [`PairwiseSketchSeeds::enclave_pair`] layout, or `None` for an enclave
/// that gave none. Every seed has two holders. Two copies that differ are a
/// `SketchTamperDetected` naming the seed and the disputed edge; a seed with no copy is
/// `ShareUnavailable`. One live copy is accepted, since no single enclave knows all three seeds.
pub fn verify_and_combine_pairwise_sketch(
    lp: &StreamLayerParams,
    seeds: &PairwiseSketchSeeds,
    vendors: &[TeeVendor; 3],
    replies: &[Option<(&[u8], &[u8])>; 3],
) -> Result<PairwiseAdditiveSketch, QuorumError> {
    if vendors[0] == vendors[1] && vendors[1] == vendors[2] {
        return Err(QuorumError::TooFewVendors { have: 1, need: 2 });
    }
    let mut by_seed: [&[u8]; 3] = [&[]; 3];
    for (j, slot) in by_seed.iter_mut().enumerate() {
        let copies: Vec<(usize, &[u8])> = sketch_seed_holders(j)
            .into_iter()
            .filter_map(|(e, k)| replies[e].map(|(a, b)| (e, if k == 0 { a } else { b })))
            .collect();
        *slot = match copies.as_slice() {
            [] => return Err(QuorumError::ShareUnavailable { share: j }),
            [(_, a)] => a,
            [(e0, a), (e1, b)] => {
                if a != b {
                    return Err(QuorumError::SketchTamperDetected { seed_idx: j, edge: (vendors[*e0], vendors[*e1]) });
                }
                a
            }
            _ => unreachable!("a seed has two holders"),
        };
    }
    let [ab_a, bc_b, ca_c] = by_seed;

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

    const VENDORS3: [TeeVendor; 3] = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro];

    #[test]
    fn privacy_needs_one_share_with_both_holders_intact() {
        let r = Rig::new();
        let q = three(&r);
        let broken = |v: &[TeeVendor]| v.iter().copied().collect::<BTreeSet<_>>();
        for v in VENDORS3 {
            assert!(privacy_holds(&q, &broken(&[v])), "one broken vendor holds two of three shares");
        }
        assert!(!privacy_holds(&q, &broken(&[TeeVendor::AmdSevSnp, TeeVendor::IntelTdx])), "two cover the ring");
        assert!(!privacy_holds(&q, &broken(&VENDORS3)));
        assert!(privacy_holds(&q[..2], &broken(&[q[0].vendor()])), "plain two-shard split");
        assert!(!privacy_holds(&q[..2], &broken(&[q[0].vendor(), q[1].vendor()])));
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

    /// `L = identity`: shard `i` answers `(s_i, s_{i+1})`, the tag of share `j` is its tag share and
    /// `L(beta_j) = beta_j`. The resolver logic is the same for every linear `L`.
    struct RingFixture {
        shares: Vec<Vec<u64>>,
        tags: Vec<Vec<u64>>,
        mac: ShareMacKey,
        total: Vec<u64>,
    }

    impl RingFixture {
        fn new(seed: &[u8]) -> Self {
            let mut next = seeded_words(seed);
            let shares = split_secret(&ternary(seed[0]), 3, &mut next).unwrap();
            let mac = ShareMacKey::generate(3, &mut next);
            let tags = (0..3).map(|j| mac.tag_share(j, 0, &shares[j])).collect();
            let total = sum_shares(&shares).unwrap();
            Self { shares, tags, mac, total }
        }

        fn honest(&self) -> Vec<Option<[Vec<u64>; 2]>> {
            (0..3).map(|i| Some([self.shares[i].clone(), self.shares[(i + 1) % 3].clone()])).collect()
        }

        fn resolve(&self, vals: &[Option<[Vec<u64>; 2]>], answers: impl Fn(usize) -> bool) -> (Resolution, usize) {
            let fetched = std::cell::Cell::new(0usize);
            let r = resolve_replicated(vals, RING_N, &self.mac, |j| self.mac.beta(j, 0), |i, slot| {
                fetched.set(fetched.get() + 1);
                answers(i).then(|| self.tags[(i + slot) % 3].clone())
            });
            (r, fetched.get())
        }
    }

    #[test]
    fn ring_resolver_completes_through_one_silent_shard_and_names_one_liar() {
        let f = RingFixture::new(b"\x05ring-resolver");
        let (r, fetched) = f.resolve(&f.honest(), |_| true);
        assert_eq!(r.combined.unwrap(), f.total);
        assert!(r.faults.is_empty());
        assert_eq!(fetched, 0, "agreeing copies need no tags");

        for dead in 0..3 {
            let mut vals = f.honest();
            vals[dead] = None;
            let (r, fetched) = f.resolve(&vals, |i| i != dead);
            assert_eq!(r.combined.unwrap(), f.total, "shard {dead} down");
            assert!(r.faults.is_empty());
            assert_eq!(fetched, 2, "the two single-copy shares are MAC-checked");
        }

        for liar in 0..3 {
            for (own, next) in [(true, false), (false, true), (true, true)] {
                let mut vals = f.honest();
                let v = vals[liar].as_mut().unwrap();
                if own {
                    v[0][9] = (v[0][9] + 1) % Q_STREAM;
                }
                if next {
                    v[1][3] = (v[1][3] + 5) % Q_STREAM;
                }
                let (r, _) = f.resolve(&vals, |_| true);
                assert_eq!(r.combined.unwrap(), f.total, "liar {liar} ({own}, {next})");
                assert_eq!(r.faults.len(), 1);
                assert!(matches!(r.faults[0], (i, ShardFaultKind::Lied { .. }) if i == liar));
            }
        }
    }

    #[test]
    fn ring_resolver_never_returns_a_wrong_sum_with_a_dead_shard_and_a_liar() {
        let f = RingFixture::new(b"\x09ring-resolver-2");
        for dead in 0..3 {
            let liar = (dead + 1) % 3;
            let mut vals = f.honest();
            vals[dead] = None;
            let v = vals[liar].as_mut().unwrap();
            v[0][0] = (v[0][0] + 1) % Q_STREAM;
            v[1][0] = (v[1][0] + 1) % Q_STREAM;
            let (r, _) = f.resolve(&vals, |i| i != dead);
            assert!(matches!(r.combined, Err(QuorumError::ShareUnavailable { .. })), "dead {dead}");
            assert!(r.faults.iter().any(|&(i, k)| i == liar && matches!(k, ShardFaultKind::Lied { .. })));
            assert!(r.faults.iter().all(|&(i, _)| i == liar));
        }
        // A liar who shifts its tag by the same error it adds to the value still fails: matching
        // `alpha * e` needs the client's MAC key.
        let mut vals = f.honest();
        vals[1] = None;
        let e = 77u64;
        vals[2].as_mut().unwrap()[0][4] = (f.shares[2][4] + e) % Q_STREAM;
        let shifted = |i: usize, slot: usize| {
            let mut t = f.tags[(i + slot) % 3].clone();
            if i == 2 && slot == 0 {
                t[4] = (t[4] + e) % Q_STREAM;
            }
            Some(t)
        };
        let r = resolve_replicated(&vals, RING_N, &f.mac, |j| f.mac.beta(j, 0), shifted);
        assert!(r.combined.is_err());
        assert_eq!(r.faults, vec![(2, ShardFaultKind::Lied { share: 2 })]);
    }

    #[test]
    fn tag_shares_are_independent_of_the_share_and_alpha() {
        // Same share, two MAC keys: the tags differ everywhere a fresh uniform pad would.
        let s = poly(3);
        let k1 = ShareMacKey::generate(3, &mut seeded_words(b"k1"));
        let k2 = ShareMacKey::generate(3, &mut seeded_words(b"k2"));
        let (t1, t2) = (k1.tag_share(0, 0, &s), k2.tag_share(0, 0, &s));
        assert!(t1.iter().zip(&t2).filter(|(a, b)| a == b).count() < 4);
        assert!(t1.iter().all(|&c| c < Q_STREAM));
        assert_ne!(k1.beta(0, 0), k1.beta(1, 0));
        assert_ne!(k1.beta(0, 0), k1.beta(0, 1));
    }
}
