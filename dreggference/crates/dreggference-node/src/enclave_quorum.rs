// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Multi-vendor attested `(t, N)` Shamir shard quorum for the `StreamReinsPIRe` secret.
//!
//! The client's secret polynomial `s` (`2048` ternary coefficients, lifted to `F_Q` with
//! `Q = Q_STREAM` prime) is Shamir-shared at degree `t` over `N` shards: shard `i` holds
//! `s(alpha_i)` at `alpha_i = i + 1`, where `s(X) = s + a_1 X + ... + a_t X^t` with uniform `a_k`
//! per coefficient ([`shamir_split`]). Any `t` shards see values independent of `s` ([`retarget`]
//! is the simulator), and any `t + 1` honest shares determine it. Each shard is a CPU enclave from
//! one of `AMD SEV-SNP`, `Intel TDX`, `AWS Nitro`, attested to run a governance-approved binary; the
//! untrusted GPU worker holds no key material.
//!
//! Every operation a shard runs on its share is `F_Q`-linear: the decryption correction
//! `A1 x + A2 tau_{-1}(x)`, the encryption mask `a x`, and the Freivalds sketch images
//! ([`shard_sketch_images`]). The replies `L(s(alpha_i))` are therefore an exact Reed-Solomon
//! codeword of degree `t`, and a round needs no particular shard:
//!
//! - it goes to every live shard and stops at the fastest `m = t + 1 + 2e` signed replies
//!   ([`QuorumConfig::round_quorum`]), so up to `N - m` dead, hung or slow shards cost nothing;
//! - [`decode_robust`] screens every coefficient with one random `SCRAPE` dual codeword. A clean
//!   batch is interpolated at `X = 0`; a coefficient that fails is Berlekamp-Welch decoded, which
//!   corrects up to `e` liars in the same round, with no retry and no abort;
//! - every liar is named, and a [`ShardBlameReceipt`] proves it to a third party: the shard's
//!   Ed448 signature, under the staked operator key its vendor evidence binds to its
//!   [`OperatorId`], over the Merkle root of its reply, `t + 1 + e` agreeing signed witnesses, and the signed dealing check
//!   ([`certify_values`]) that rules out a dealer framing an honest shard with a bad share.
//!
//! A receipt opens one Merkle leaf of `t + 2 + e` shares, enough to interpolate it. So every
//! reply is blinded by a degree-`t` sharing of a mask only the client can remove
//! ([`reply_mask`]): each dealing carries `MERKLE_LEAF * e` pad scalars, and the at most `e`
//! receipts of a session see jointly uniform masks on whatever they open. Without the pads a
//! receipt would hand the worker the correction `d` (or `a s`) on 64 coefficients, and with them
//! the plaintext there.
//!
//! Diversity is a cap, not a vendor count. A [`ShardDomain`] is `(silicon vendor, operator)`, and
//! no domain may hold more than `max_per_vendor <= t` shards, so a whole broken domain plus
//! `t - max_per_vendor` further shards learn nothing. `max_per_silicon` caps the shards on one
//! silicon vendor; the quorum survives a break of a whole vendor only when it is `<= t`
//! ([`QuorumConfig::silicon_break_safe`]), which with three vendors bounds `N <= 3t`.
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
//! `lean/Dreggference/EnclaveQuorum.lean` proves the pinning rules and the one-honest-share privacy
//! argument for an additive split; [`retarget`] is the threshold form of its `reshare`.

use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicBool, Ordering};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    tau, DirectStreamSketch, KskUpload, StreamLayerParams, StreamParams, Q_STREAM, STREAM_Q_BITS, STREAM_Q_FOLD,
    STREAM_SKETCH_TAU,
};
use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use dregg_id::node::OperatorId;
use dregg_id::slash::{verify_signed_statement, FraudKind, FraudProofEnvelope, FraudStatement};
use dregg_id::x448::X448Public;
use sha2::{Digest, Sha256, Sha384};
use share_fountain::packed_pss::{
    barycentric_weights_mod, berlekamp_welch_decode_mod, lagrange_matrix_mod, mod_inv, poly_eval_mod,
    poly_interp_mod, scrape_dual_weights,
};
use thiserror::Error;
use zeroize::Zeroize;

pub use tee_verify_core::{Evidence, TeeVendor, TrustAnchors, VerifyPolicy, VerifyTime};

use crate::ntt_q;

/// Ring degree of the `Everyday80` `StreamReinsPIRe` profile.
pub const RING_N: usize = 2048;
pub const QUOTE_DOMAIN: &[u8] = b"DRGQUORUM/QUOTE/v1";
/// Binds a shard's staked `OperatorId`, epoch, X448 key, ML-KEM-768 key hash and Ed448
/// reply-signing key into one quoted digest.
pub const SHARD_BIND_DOMAIN: &[u8] = b"DRGQUORUM/BIND/v3";
const REPLY_DOMAIN: &[u8] = b"DRGQUORUM/REPLY/v1";
const REQUEST_DOMAIN: &[u8] = b"DRGQUORUM/REQUEST/v1";
const CERTIFY_DOMAIN: &[u8] = b"DRGQUORUM/CERTIFY/v1";
/// The most shards one quorum may have (evaluation points `1..=MAX_SHARDS`).
pub const MAX_SHARDS: usize = 256;
/// Coefficients per Merkle leaf of a signed reply.
pub const MERKLE_LEAF: usize = 64;
/// The wire opcode of the dealing check, which every [`ShardBlameReceipt`] carries.
pub const OP_CERTIFY: u8 = 10;
/// Independent random combinations per dealing check: a malformed dealing passes with `<= (t / Q)^2`.
pub const CERTIFY_PROBES: usize = 2;
const MASK_DOMAIN: &[u8] = b"DRGQUORUM/MASK/v1";
const DEAL_CFG_DOMAIN: &[u8] = b"DRGQUORUM/DEAL_CFG/v1";
const MASK_POLY_DOMAIN: &[u8] = b"DRGQUORUM/MASK_POLY/v1";
/// Domain separator for per-connection shard-contributed session nonces (`SHAKE256`).
pub const SESSION_NONCE_V2_DOMAIN: &[u8] = b"DRGQRM02/session-v2";
/// Domain separator for joint quorum dealing nonces (`BLAKE3` over `client_nonce || certify_body`).
pub const DEALING_NONCE_V2_DOMAIN: &[u8] = b"DRGQRM02/dealing-nonce-v2";

/// Derive a shard connection's joint session nonce from the client's `HELLO` nonce, the shard's
/// fresh CSPRNG `shard_nonce`, and the shard's staked [`OperatorId`]:
/// `SHAKE256("DRGQRM02/session-v2" || client_nonce || shard_nonce || operator_id)`.
///
/// Guarantees that two concurrent or replayed connections sending identical `client_nonce` always
/// receive independent `session_nonce`s and can never share a `CorruptQuorumShard` signing slot.
pub fn derive_shard_session_nonce(
    client_nonce: &[u8; 32],
    shard_nonce: &[u8; 32],
    operator: &OperatorId,
) -> [u8; 32] {
    dreggference_wire::ed448_slash::shake256_32_parts(&[
        SESSION_NONCE_V2_DOMAIN,
        client_nonce,
        shard_nonce,
        operator.as_bytes(),
    ])
}

/// Derive the shared dealing nonce for `certify_values` and `reply_mask` from `client_nonce` and
/// the `OP_CERTIFY` body (which commits to every shard's `(alpha, share_root, shard_nonce)`).
/// Every honest shard verifies its own fresh `shard_nonce` is bound at its `alpha` in `certify_body`
/// before certifying, so all shards in one quorum compute the same `dealing_nonce` while separate
/// connections to a shard receive distinct dealing nonces and never reuse `reply_mask` key streams.
pub fn derive_dealing_nonce(client_nonce: &[u8; 32], certify_body: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DEALING_NONCE_V2_DOMAIN);
    h.update(client_nonce);
    h.update(&(certify_body.len() as u64).to_le_bytes());
    h.update(certify_body);
    *h.finalize().as_bytes()
}

#[derive(Clone, Debug, Error, PartialEq, Eq)]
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
    #[error("claimed operator id is not derived from the shard's signing key and pq root")]
    OperatorNotBound,
    #[error("two quotes carry the same shard key")]
    DuplicateShardKey,
    #[error("{have} distinct vendors attested, {need} required")]
    TooFewVendors { have: usize, need: usize },
    #[error("a share needs coefficients below Q_STREAM and the agreed length")]
    BadShare,
    #[error("quorum needs at least two shards")]
    TooFewShards,
    #[error("quorum config: {0}")]
    BadConfig(String),
    #[error("{have} shards in domain {vendor:?}/{operator}, at most {cap} allowed")]
    DomainOverCap { vendor: TeeVendor, operator: String, have: usize, cap: usize },
    #[error("{have} shards on {vendor:?} silicon, at most {cap} allowed")]
    SiliconOverCap { vendor: TeeVendor, have: usize, cap: usize },
    #[error("{have} shards attested, {need} required: {reasons}")]
    TooFewAttested { have: usize, need: usize, reasons: String },
    #[error("{have} valid shard replies, {need} required")]
    TooFewReplies { have: usize, need: usize },
    #[error("coefficient {coordinate}: more than {max} shards lied (beyond the configured bound)")]
    TooManyLiars { coordinate: usize, max: usize },
    #[error("invalid sketch: {0}")]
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

/// The quoted shard key: one digest over the staked operator, the session's channel keys and the
/// operator's reply-signing key, so the evidence that admits a shard also vouches for every reply
/// it signs and names the bond that answers for it.
///
/// `SHA-256(SHARD_BIND_DOMAIN || operator || epoch (8 B LE) || x448_pk (56 B) || mlkem_ek_hash
/// (BLAKE3 of the 1184-byte encapsulation key) || ed448_pk (57 B))`.
pub fn shard_binding(
    operator: &OperatorId,
    epoch: u64,
    x448_pk: &X448Public,
    mlkem_ek_hash: &[u8; 32],
    sig_pk: &Ed448VerifyingKey,
) -> [u8; 32] {
    let mut h = Sha256::new();
    h.update(SHARD_BIND_DOMAIN);
    h.update(operator.as_bytes());
    h.update(epoch.to_le_bytes());
    h.update(x448_pk.as_bytes());
    h.update(mlkem_ek_hash);
    h.update(sig_pk.as_bytes());
    h.finalize().into()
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

// ---------------------------------------------------------------------------------------------
// (t, N) quorum shape and diversity
// ---------------------------------------------------------------------------------------------

/// The shape of a quorum: Shamir degree `t` (privacy against any `t` shards), `N` shards, up to `e`
/// Byzantine shards corrected in-band, and the diversity caps.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuorumConfig {
    pub threshold_t: usize,
    pub total_n: usize,
    pub max_byzantine_e: usize,
    /// Shards per [`ShardDomain`] (silicon vendor and operator); at most `t`.
    pub max_per_vendor: usize,
    /// Shards per silicon vendor. `<= t` makes a break of the whole vendor harmless.
    pub max_per_silicon: usize,
}

impl QuorumConfig {
    /// `(t, N, e)` with the default caps: `max_per_vendor = max(1, t / 2)`, so a whole domain
    /// plus as many colluding shards again stay within `t`, and `max_per_silicon = t`.
    pub fn new(threshold_t: usize, total_n: usize, max_byzantine_e: usize) -> Result<Self, QuorumError> {
        let cfg = Self {
            threshold_t,
            total_n,
            max_byzantine_e,
            max_per_vendor: (threshold_t / 2).max(1),
            max_per_silicon: threshold_t,
        };
        cfg.validate()?;
        Ok(cfg)
    }

    pub fn validate(&self) -> Result<(), QuorumError> {
        let (t, n, e) = (self.threshold_t, self.total_n, self.max_byzantine_e);
        let bad = |m: String| Err(QuorumError::BadConfig(m));
        if t == 0 {
            return bad("threshold t must be at least 1 (t = 0 hands the secret to every shard)".into());
        }
        if e == 0 {
            return bad("max_byzantine_e must be at least 1: a round with no redundancy cannot catch a liar".into());
        }
        if n > MAX_SHARDS {
            return bad(format!("at most {MAX_SHARDS} shards"));
        }
        if t > MAX_SHARDS || e > MAX_SHARDS {
            return bad(format!("threshold t = {t} and max_byzantine_e = {e} must be at most {MAX_SHARDS}"));
        }
        if n < self.round_quorum() {
            return bad(format!("N = {n} < t + 1 + 2e = {}", self.round_quorum()));
        }
        if self.max_per_vendor == 0 || self.max_per_vendor > t {
            return bad(format!("max_per_vendor = {} must be in 1..=t = {t}", self.max_per_vendor));
        }
        if self.max_per_silicon == 0 {
            return bad("max_per_silicon must be at least 1".into());
        }
        Ok(())
    }

    /// Replies a round waits for: `t + 1` to interpolate and `2e` to correct `e` liars.
    pub const fn round_quorum(&self) -> usize {
        self.threshold_t + 1 + 2 * self.max_byzantine_e
    }

    /// The fewest replies a round can still decode from: with `t + 1 + e` consistent replies at
    /// least `t + 1` are honest.
    pub const fn min_replies(&self) -> usize {
        self.threshold_t + 1 + self.max_byzantine_e
    }

    /// Whether a break of an entire silicon vendor leaves the secret hidden.
    pub const fn silicon_break_safe(&self) -> bool {
        self.max_per_silicon <= self.threshold_t
    }
}

/// A failure domain: the shards one silicon vendor and one operator could break together.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ShardDomain {
    pub vendor: TeeVendor,
    pub operator: String,
}

/// Enforce both diversity caps over the shards' domains.
pub fn check_diversity(cfg: &QuorumConfig, domains: &[ShardDomain]) -> Result<(), QuorumError> {
    let mut seen = BTreeSet::new();
    for d in domains {
        if !seen.insert(d) {
            continue;
        }
        let have = domains.iter().filter(|x| *x == d).count();
        if have > cfg.max_per_vendor {
            return Err(QuorumError::DomainOverCap {
                vendor: d.vendor,
                operator: d.operator.clone(),
                have,
                cap: cfg.max_per_vendor,
            });
        }
        let silicon = domains.iter().filter(|x| x.vendor == d.vendor).count();
        if silicon > cfg.max_per_silicon {
            return Err(QuorumError::SiliconOverCap { vendor: d.vendor, have: silicon, cap: cfg.max_per_silicon });
        }
    }
    Ok(())
}

/// The shards an adversary reads after breaking `silicon` vendors, `domains_broken` domains and
/// the individual shards in `extra`.
pub fn exposed_shards(
    domains: &[ShardDomain],
    silicon: &BTreeSet<TeeVendor>,
    domains_broken: &BTreeSet<ShardDomain>,
    extra: &BTreeSet<usize>,
) -> BTreeSet<usize> {
    (0..domains.len())
        .filter(|i| silicon.contains(&domains[*i].vendor) || domains_broken.contains(&domains[*i]) || extra.contains(i))
        .collect()
}

/// The secret stays hidden exactly when at most `t` shares are exposed.
pub fn privacy_holds(cfg: &QuorumConfig, exposed: &BTreeSet<usize>) -> bool {
    exposed.len() <= cfg.threshold_t
}

// ---------------------------------------------------------------------------------------------
// Shamir sharing over F_Q
// ---------------------------------------------------------------------------------------------

const MASK_58: u64 = (1u64 << STREAM_Q_BITS) - 1;

/// Exact branchless reduction `v mod Q_STREAM` for any `v: u128`, using `2^58 == STREAM_Q_FOLD (mod Q_STREAM)`.
#[inline]
fn reduce_u128_q(v: u128) -> u64 {
    let f = STREAM_Q_FOLD as u128;
    // v < 2^128 => v_hi < 2^70 => t1 < 9 * 2^98 < 2^102.
    let t1 = ((v as u64 & MASK_58) as u128).wrapping_add((v >> STREAM_Q_BITS).wrapping_mul(f));
    // t1_hi < 9 * 2^40 => t2 < 81 * 2^68 + 2^58 < 2^75.
    let t2 = ((t1 as u64 & MASK_58) as u128).wrapping_add((t1 >> STREAM_Q_BITS).wrapping_mul(f));
    // t2_hi <= 82944 => s <= (2^58 - 1) + 82944 * STREAM_Q_FOLD < 2 * Q_STREAM.
    let s = (t2 as u64 & MASK_58).wrapping_add(((t2 >> STREAM_Q_BITS) as u64).wrapping_mul(STREAM_Q_FOLD));
    if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s }
}

#[inline]
fn add_q(a: u64, b: u64) -> u64 {
    let s = a.wrapping_add(b);
    if s >= Q_STREAM { s.wrapping_sub(Q_STREAM) } else { s }
}

#[inline]
fn sub_q(a: u64, b: u64) -> u64 {
    if a >= b { a.wrapping_sub(b) } else { a.wrapping_add(Q_STREAM).wrapping_sub(b) }
}

#[inline]
fn mul_q(a: u64, b: u64) -> u64 {
    reduce_u128_q((a as u128).wrapping_mul(b as u128))
}

/// The evaluation point of shard `i` (`0`-based): `alpha_i = i + 1`, never `0`.
pub const fn alpha(i: usize) -> u64 {
    i as u64 + 1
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
pub fn uniform_q(next: &mut impl FnMut() -> u64) -> u64 {
    let mask = (1u64 << STREAM_Q_BITS) - 1;
    loop {
        let v = next() & mask;
        if v < Q_STREAM {
            return v;
        }
    }
}

/// Shamir-share every coefficient of `secret` at degree `t` over the `N` shards of `cfg`:
/// `out[i][c] = secret[c] + sum_k a_{k,c} alpha_i^k` with fresh uniform `a_{k,c}` from `next`
/// (an OS RNG in production).
pub fn shamir_split(
    secret: &[u64],
    cfg: &QuorumConfig,
    next: &mut impl FnMut() -> u64,
) -> Result<Vec<Vec<u64>>, QuorumError> {
    cfg.validate()?;
    if secret.iter().any(|&c| c >= Q_STREAM) {
        return Err(QuorumError::BadShare);
    }
    let (t, n) = (cfg.threshold_t, cfg.total_n);
    let mut out = vec![Vec::with_capacity(secret.len()); n];
    let mut coef = vec![0u64; t];
    for &s0 in secret {
        for c in coef.iter_mut() {
            *c = uniform_q(next);
        }
        for (i, share) in out.iter_mut().enumerate() {
            let x = alpha(i);
            let mut acc = 0u64;
            for &c in coef.iter().rev() {
                acc = add_q(mul_q(acc, x), c);
            }
            share.push(add_q(mul_q(acc, x), s0));
        }
    }
    coef.zeroize();
    Ok(out)
}

/// `P(0)` coefficient-wise for the degree-`<= len - 1` polynomial through `(xs[j], ys[j])`.
pub fn interpolate_at_zero(xs: &[u64], ys: &[&[u64]]) -> Vec<u64> {
    let lambda = &lagrange_matrix_mod(xs, &[0], Q_STREAM)[0];
    let count = ys.first().map_or(0, |y| y.len());
    (0..count).map(|c| dot_column(lambda, ys.iter().map(|y| y[c]))).collect()
}

/// The threshold form of `reshare` in `EnclaveQuorum.lean`: re-target a sharing from secret `from`
/// to secret `to` without moving any share in `exposed` (at most `t` shards). It adds
/// `(to - from) Z(X)` with `Z(0) = 1` and `Z(alpha_j) = 0` on the exposed shards, a polynomial of
/// degree `|exposed| <= t`, so the result is again a degree-`t` sharing. That a sharing of every
/// other secret agrees with what the exposed shards hold is why their view is independent of it.
pub fn retarget(
    shares: &[Vec<u64>],
    exposed: &BTreeSet<usize>,
    t: usize,
    from: &[u64],
    to: &[u64],
) -> Result<Vec<Vec<u64>>, QuorumError> {
    if exposed.len() > t || exposed.iter().any(|&j| j >= shares.len()) {
        return Err(QuorumError::BadConfig(format!("{} exposed shards exceed t = {t}", exposed.len())));
    }
    let denom = exposed.iter().fold(1u64, |d, &j| mul_q(d, sub_q(0, alpha(j))));
    let inv = mod_inv(denom, Q_STREAM);
    let z = |x: u64| mul_q(exposed.iter().fold(1u64, |p, &j| mul_q(p, sub_q(x, alpha(j)))), inv);
    Ok(shares
        .iter()
        .enumerate()
        .map(|(i, sh)| {
            let zi = z(alpha(i));
            sh.iter().zip(from.iter().zip(to)).map(|(&v, (&f, &g))| add_q(v, mul_q(sub_q(g, f), zi))).collect()
        })
        .collect())
}

/// `tau_{-1}`: the automorphism `X -> X^{-1} = X^{2N - 1}`.
pub fn tau_minus_one(p: &[u64]) -> Vec<u64> {
    tau(2 * p.len() - 1, p)
}

/// One shard's contribution `A1 * x + A2 * tau_{-1}(x)` for its share `x`.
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

// ---------------------------------------------------------------------------------------------
// Robust decoding: SCRAPE screen, Berlekamp-Welch on the coefficients that fail
// ---------------------------------------------------------------------------------------------

/// `sum_j w_j y_j mod Q` for up to [`MAX_SHARDS`] terms (`256 * 2^116 < 2^128`).
#[inline]
fn dot_column(w: &[u64], ys: impl Iterator<Item = u64>) -> u64 {
    let mut s = 0u128;
    for (&a, b) in w.iter().zip(ys) {
        s = s.wrapping_add((a as u128).wrapping_mul(b as u128));
    }
    reduce_u128_q(s)
}

/// A responder (index into the decoder input) whose value at `coordinate` is off the polynomial
/// at least `t + 1 + e` other responders agree on. Every responder never convicted agrees with it
/// there, which is where a blame receipt takes its witnesses from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Conviction {
    pub responder: usize,
    pub coordinate: usize,
}

#[derive(Debug, PartialEq, Eq)]
pub struct Decoded {
    /// The shared value at `X = 0`, every coordinate.
    pub value: Vec<u64>,
    pub convictions: Vec<Conviction>,
}

/// Decode `r` replies `(xs[j], ys[j])` of a degree-`t` codeword with up to `e` liars. Needs
/// `r >= max(t + 1 + e, t + 2)`: the screen needs one redundant reply even when `e = 0`.
///
/// One random dual codeword (`SCRAPE`, fresh `rho` from `rho_source`, drawn after every reply is
/// in) screens all coordinates at `r` multiplications each; a lie escapes it with probability
/// `<= (r - t - 2) / Q`. The first coordinate that fails is Berlekamp-Welch decoded over the
/// remaining responders, every disagreeing responder is convicted and dropped, and the screen
/// resumes there with the smaller set; at most `e` such steps. A decode is accepted only when
/// at least `t + 1 + e` responders agree, so at least `t + 1` honest ones fix the polynomial
/// however the liars chose their values. More than `e` liars is [`QuorumError::TooManyLiars`],
/// never a wrong value.
pub fn decode_robust(
    xs: &[u64],
    ys: &[&[u64]],
    t: usize,
    e: usize,
    rho_source: &mut impl FnMut() -> u64,
) -> Result<Decoded, QuorumError> {
    let r = xs.len();
    let Some(need) = t.checked_add(1).and_then(|v| v.checked_add(e)) else {
        return Err(QuorumError::BadShare);
    };
    let min_need = need.max(t.saturating_add(2));
    if t == 0 || ys.len() != r || r < min_need {
        return Err(QuorumError::TooFewReplies { have: r, need: min_need });
    }
    let mut seen_x = BTreeSet::new();
    if xs.iter().any(|&x| x == 0 || x >= Q_STREAM || !seen_x.insert(x)) {
        return Err(QuorumError::BadShare);
    }
    let count = ys[0].len();
    if ys.iter().any(|y| y.len() != count || y.iter().any(|&v| v >= Q_STREAM)) {
        return Err(QuorumError::BadShare);
    }
    let mut live: Vec<usize> = (0..r).collect();
    let mut convictions: Vec<Conviction> = Vec::new();
    let mut from = 0usize;
    loop {
        let lx: Vec<u64> = live.iter().map(|&j| xs[j]).collect();
        let bary = barycentric_weights_mod(&lx, Q_STREAM);
        let rho = loop {
            let v = uniform_q(rho_source);
            if v != 0 {
                break v;
            }
        };
        let w = scrape_dual_weights(&lx, &bary, t, rho, Q_STREAM);
        let Some(c) = (from..count).find(|&c| dot_column(&w, live.iter().map(|&j| ys[j][c])) != 0) else {
            break;
        };
        let column: Vec<u64> = live.iter().map(|&j| ys[j][c]).collect();
        let too_many = QuorumError::TooManyLiars { coordinate: c, max: e };
        let bw = berlekamp_welch_decode_mod(&lx, &column, t, Q_STREAM).map_err(|_| too_many.clone())?;
        let liars: BTreeSet<usize> = bw.liar_positions.iter().map(|&p| live[p]).collect();
        if liars.is_empty() || convictions.len() + liars.len() > e || live.len() - liars.len() < need.max(t + 2) {
            return Err(too_many);
        }
        live.retain(|j| !liars.contains(j));
        convictions.extend(liars.into_iter().map(|l| Conviction { responder: l, coordinate: c }));
        from = c;
    }
    let x0: Vec<u64> = live[..t + 1].iter().map(|&j| xs[j]).collect();
    let y0: Vec<&[u64]> = live[..t + 1].iter().map(|&j| ys[j]).collect();
    Ok(Decoded { value: interpolate_at_zero(&x0, &y0), convictions })
}

// ---------------------------------------------------------------------------------------------
// Signed replies: a Merkle root over the coefficients under the shard's attested Ed448 key
// ---------------------------------------------------------------------------------------------

fn leaf_hash(idx: usize, chunk: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGQUORUM/MERKLE/leaf");
    h.update(&(idx as u64).to_le_bytes());
    for v in chunk {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

fn node_hash(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRGQUORUM/MERKLE/node");
    h.update(l);
    h.update(r);
    *h.finalize().as_bytes()
}

/// Every level of the tree, leaves first. An odd node at the end of a level is carried up as is.
fn merkle_levels(values: &[u64]) -> Vec<Vec<[u8; 32]>> {
    let mut level: Vec<[u8; 32]> = if values.is_empty() {
        vec![leaf_hash(0, &[])]
    } else {
        values.chunks(MERKLE_LEAF).enumerate().map(|(i, c)| leaf_hash(i, c)).collect()
    };
    let mut out = Vec::new();
    while level.len() > 1 {
        let next = level.chunks(2).map(|p| if p.len() == 2 { node_hash(&p[0], &p[1]) } else { p[0] }).collect();
        out.push(std::mem::replace(&mut level, next));
    }
    out.push(level);
    out
}

/// The root a shard signs over its reply's coefficients.
pub fn payload_root(values: &[u64]) -> [u8; 32] {
    merkle_levels(values).last().expect("a root")[0]
}

/// The siblings from leaf `leaf` up to the root.
pub fn merkle_path(values: &[u64], leaf: usize) -> Vec<[u8; 32]> {
    let levels = merkle_levels(values);
    let mut idx = leaf;
    let mut path = Vec::new();
    for lvl in &levels[..levels.len() - 1] {
        if let Some(s) = lvl.get(idx ^ 1) {
            path.push(*s);
        }
        idx /= 2;
    }
    path
}

/// Whether `chunk` is leaf `leaf` of a `count`-coefficient reply with root `root`.
pub fn merkle_verify(root: &[u8; 32], count: u64, leaf: usize, chunk: &[u64], path: &[[u8; 32]]) -> bool {
    let count = count as usize;
    let leaves = count.div_ceil(MERKLE_LEAF).max(1);
    if leaf >= leaves {
        return false;
    }
    if chunk.len() != MERKLE_LEAF.min(count.saturating_sub(leaf * MERKLE_LEAF)) {
        return false;
    }
    let (mut h, mut idx, mut width) = (leaf_hash(leaf, chunk), leaf, leaves);
    let mut p = path.iter();
    while width > 1 {
        if (idx ^ 1) < width {
            let Some(s) = p.next() else { return false };
            h = if idx & 1 == 0 { node_hash(&h, s) } else { node_hash(s, &h) };
        }
        idx /= 2;
        width = width.div_ceil(2);
    }
    p.next().is_none() && h == *root
}

/// Digest of one request (`op` and its sealed body), the same for every shard addressed.
pub fn request_digest(op: u8, body: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(REQUEST_DOMAIN);
    h.update(&[op]);
    h.update(&(body.len() as u64).to_le_bytes());
    h.update(body);
    *h.finalize().as_bytes()
}

/// What a shard signs for every computed reply.
///
/// The signature is an Ed448 signature, under the shard operator's staked key, over the
/// [`FraudStatement`] of [`ReplyHeader::statement`]: `kind = CorruptQuorumShard`, the operator's
/// epoch, `session_id = session_nonce`, `round_or_step = op << 32 | round`, the operator id, and
/// `payload_digest = BLAKE3(message())`. Every reply is thereby already a slashable commitment:
/// it is harmless while the reply is on the codeword, and it is the `stmt_a` of the
/// [`FraudProofEnvelope`] that [`ShardBlameReceipt::to_fraud_envelope`] builds once it is not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReplyHeader {
    pub session_nonce: [u8; 32],
    pub alpha: u64,
    pub round: u32,
    pub op: u8,
    pub request_digest: [u8; 32],
    pub count: u64,
    pub payload_root: [u8; 32],
}

impl ReplyHeader {
    pub fn message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(REPLY_DOMAIN.len() + 32 + 8 + 4 + 1 + 32 + 8 + 32);
        m.extend_from_slice(REPLY_DOMAIN);
        m.extend_from_slice(&self.session_nonce);
        m.extend_from_slice(&self.alpha.to_le_bytes());
        m.extend_from_slice(&self.round.to_le_bytes());
        m.push(self.op);
        m.extend_from_slice(&self.request_digest);
        m.extend_from_slice(&self.count.to_le_bytes());
        m.extend_from_slice(&self.payload_root);
        m
    }

    /// The slashable statement this header is signed as, for the operator `operator` at `epoch`.
    pub fn statement(&self, epoch: u64, operator: &OperatorId) -> FraudStatement {
        FraudStatement {
            kind: FraudKind::CorruptQuorumShard,
            epoch,
            session_id: self.session_nonce,
            round_or_step: (u64::from(self.op) << 32) | u64::from(self.round),
            accused_operator: *operator,
            payload_digest: *blake3::hash(&self.message()).as_bytes(),
        }
    }

    /// Sign as the operator `operator` at `epoch` holding `key`.
    pub fn sign(&self, key: &Ed448SigningKey, epoch: u64, operator: &OperatorId) -> Ed448Signature {
        self.statement(epoch, operator).sign(key)
    }

    /// Whether `sig` is `signer`'s signature over this header.
    pub fn verify(&self, signer: &AttestedSigner, sig: &Ed448Signature) -> bool {
        verify_signed_statement(&signer.sig_pk, &self.statement(signer.epoch, &signer.operator), sig).is_ok()
    }
}

// ---------------------------------------------------------------------------------------------
// The dealing check: shards sign random combinations of their committed shares
// ---------------------------------------------------------------------------------------------

/// `(alpha, Merkle root of the share, shard_nonce)` for every shard dealt to.
pub type ShareRoots = Vec<(u64, [u8; 32], [u8; 32])>;

/// Domain-separated commitment to one dealing's non-share metadata (`pad_e || provision_header`).
/// Bound into [`certify_body`] so every shard verifies all shards received identical dealing
/// parameters before signing `OP_CERTIFY`, closing dealer metadata-equivocation framing.
pub fn deal_config_digest(pad_e: usize, header: &[u8]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(DEAL_CFG_DOMAIN);
    h.update(&(pad_e as u32).to_le_bytes());
    h.update(header);
    *h.finalize().as_bytes()
}

/// Content-addressed commitment to `(blocks, a1 || a2)` loaded via `OP_LOAD_MASK`, preventing a
/// malicious dealer from loading different mask polynomials under one `mask_id` on different shards.
pub fn mask_poly_digest(blocks: usize, flat: &[u64]) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(MASK_POLY_DOMAIN);
    h.update(&(blocks as u32).to_le_bytes());
    for &v in flat {
        h.update(&v.to_le_bytes());
    }
    *h.finalize().as_bytes()
}

/// `session_id || count || config_digest || k || k x (alpha || share root || shard_nonce)`:
/// the dealing metadata commitment, share roots, and per-shard CSPRNG nonces of one dealing.
pub fn certify_body(
    session_id: u32,
    count: u64,
    config_digest: &[u8; 32],
    roots: &[(u64, [u8; 32], [u8; 32])],
) -> Vec<u8> {
    let mut b = Vec::with_capacity(48 + roots.len() * 72);
    b.extend_from_slice(&session_id.to_le_bytes());
    b.extend_from_slice(&count.to_le_bytes());
    b.extend_from_slice(config_digest);
    b.extend_from_slice(&(roots.len() as u32).to_le_bytes());
    for (a, r, sn) in roots {
        b.extend_from_slice(&a.to_le_bytes());
        b.extend_from_slice(r);
        b.extend_from_slice(sn);
    }
    b
}

/// The parsed [`certify_body`], or `None` if malformed or containing invalid/duplicate alphas.
pub fn parse_certify_body(body: &[u8]) -> Option<(u32, u64, [u8; 32], ShareRoots)> {
    let id = u32::from_le_bytes(body.get(..4)?.try_into().ok()?);
    let count = u64::from_le_bytes(body.get(4..12)?.try_into().ok()?);
    let config_digest: [u8; 32] = body.get(12..44)?.try_into().ok()?;
    let k = u32::from_le_bytes(body.get(44..48)?.try_into().ok()?) as usize;
    let rest = body.get(48..)?;
    if k == 0 || k > MAX_SHARDS || rest.len() != k * 72 {
        return None;
    }
    let mut seen = BTreeSet::new();
    let mut roots = Vec::with_capacity(k);
    for c in rest.chunks_exact(72) {
        let a = u64::from_le_bytes(c[..8].try_into().expect("8"));
        if a == 0 || a >= Q_STREAM || !seen.insert(a) {
            return None;
        }
        roots.push((
            a,
            c[8..40].try_into().expect("32"),
            c[40..72].try_into().expect("32"),
        ));
    }
    Some((id, count, config_digest, roots))
}

/// Pad scalars dealt with every share: [`MERKLE_LEAF`]` * e` reply pads, then the
/// [`CERTIFY_PROBES`] pads of the dealing check.
pub const fn pad_len(e: usize) -> usize {
    MERKLE_LEAF * e + CERTIFY_PROBES
}

/// A shard's answer to the dealing check over its dealt vector `x` (payload, reply pads, then the
/// [`CERTIFY_PROBES`] check pads `p`): `sum_c gamma_{k,c} x_c + p_k`, with `gamma` expanded from
/// the session nonce and the request body, which commits to every shard's root. Honest shares of
/// one degree-`t` dealing give a degree-`t` codeword; a dealer that handed some shard an
/// off-polynomial vector is caught except with probability `1 / Q` per probe, and could not
/// choose `gamma` because the shards fixed their roots first. The pads keep the opened value
/// uniform, so the check says nothing about the secret.
pub fn certify_values(session_nonce: &[u8; 32], body: &[u8], dealt: &[u64]) -> [u64; CERTIFY_PROBES] {
    assert!(dealt.len() >= CERTIFY_PROBES, "dealt vector shorter than CERTIFY_PROBES");
    let (share, pads) = dealt.split_at(dealt.len() - CERTIFY_PROBES);
    let mut h = blake3::Hasher::new();
    h.update(CERTIFY_DOMAIN);
    h.update(session_nonce);
    h.update(body);
    let mut xof = h.finalize_xof();
    let mut buf = [0u8; 1024];
    let mut pos = buf.len();
    let mut next = || {
        if pos == buf.len() {
            xof.fill(&mut buf);
            pos = 0;
        }
        let w = u64::from_le_bytes(buf[pos..pos + 8].try_into().expect("8"));
        pos += 8;
        w
    };
    let mut acc = [0u128; CERTIFY_PROBES];
    let mut out = [0u64; CERTIFY_PROBES];
    for (c, &x) in share.iter().enumerate() {
        let xu = x as u128;
        for (a, o) in acc.iter_mut().zip(out.iter_mut()) {
            *a = a.wrapping_add((uniform_q(&mut next) as u128).wrapping_mul(xu));
            if c & 1023 == 1023 {
                *o = add_q(*o, reduce_u128_q(*a));
                *a = 0;
            }
        }
    }
    for ((a, o), &p) in acc.iter().zip(out.iter_mut()).zip(pads) {
        *o = add_q(add_q(*o, reduce_u128_q(*a)), p);
    }
    out
}

/// The `e` mask coefficients of coordinate `c` of the reply to request `(round, digest)`: 16-byte
/// words of one BLAKE3 XOF, reduced mod `Q` (bias `< 2^-70`), at a fixed offset per coordinate.
fn mask_reader(session_nonce: &[u8; 32], round: u32, digest: &[u8; 32]) -> blake3::OutputReader {
    let mut h = blake3::Hasher::new();
    h.update(MASK_DOMAIN);
    h.update(session_nonce);
    h.update(&round.to_le_bytes());
    h.update(digest);
    h.finalize_xof()
}

#[inline]
fn next_coeff(xof: &mut blake3::OutputReader) -> u64 {
    let mut w = [0u8; 16];
    xof.fill(&mut w);
    reduce_u128_q(u128::from_le_bytes(w))
}

/// The coefficients `h_{c,k}` of [`reply_mask`] at coordinate `c`.
pub fn mask_coefficients(session_nonce: &[u8; 32], round: u32, digest: &[u8; 32], e: usize, c: usize) -> Vec<u64> {
    let mut xof = mask_reader(session_nonce, round, digest);
    xof.set_position((c as u64).checked_mul(e as u64).and_then(|v| v.checked_mul(16)).expect("mask XOF offset"));
    (0..e).map(|_| next_coeff(&mut xof)).collect()
}

/// The blinding of one reply: `r[c] = sum_k h_{c,k} w[(c mod MERKLE_LEAF) e + k]` over `count`
/// coordinates, for reply pads `w` (`MERKLE_LEAF * e` scalars, `e >= 1`). Linear in `w`: a shard
/// applies it to its pad shares and adds a share of the mask, the client applies it to the pads it
/// dealt and subtracts the mask. A receipt opens one leaf, so each pad offset is seen at most once
/// per receipt; with at most `e` receipts per session and independent `h`, the opened masks are
/// uniform.
pub fn reply_mask(session_nonce: &[u8; 32], round: u32, digest: &[u8; 32], pads: &[u64], count: usize) -> Vec<u64> {
    assert!(
        !pads.is_empty() && pads.len() % MERKLE_LEAF == 0,
        "reply_mask requires MERKLE_LEAF * e pads with e >= 1"
    );
    let e = pads.len() / MERKLE_LEAF;
    let mut xof = mask_reader(session_nonce, round, digest);
    let mut buf = [0u8; 1024];
    let mut pos = buf.len();
    let mut out = Vec::with_capacity(count);
    for c in 0..count {
        let base = (c & (MERKLE_LEAF - 1)) * e;
        let w = &pads[base..base + e];
        let mut s = 0u128;
        for &x in w {
            if pos == buf.len() {
                xof.fill(&mut buf);
                pos = 0;
            }
            let h = reduce_u128_q(u128::from_le_bytes(buf[pos..pos + 16].try_into().expect("16")));
            pos += 16;
            s = s.wrapping_add((h as u128).wrapping_mul(x as u128));
        }
        out.push(reduce_u128_q(s));
    }
    out
}

// ---------------------------------------------------------------------------------------------
// Third-party blame receipts
// ---------------------------------------------------------------------------------------------

/// A shard's attested identity: the quote, the staked operator it claims, and the key material
/// its quoted digest binds.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AttestedSigner {
    pub quote: ShardQuote,
    /// `OperatorId::derive(&sig_pk, &pq_root)`: the bonded operator that answers for this shard.
    pub operator: OperatorId,
    pub pq_root: [u8; 32],
    /// The staking epoch the operator signs its replies under.
    pub epoch: u64,
    pub x448_pk: X448Public,
    /// BLAKE3 of the shard's ML-KEM-768 encapsulation key.
    pub mlkem_ek_hash: [u8; 32],
    pub sig_pk: Ed448VerifyingKey,
}

impl AttestedSigner {
    /// The quoted digest these keys must match ([`shard_binding`]).
    pub fn binding(&self) -> [u8; 32] {
        shard_binding(&self.operator, self.epoch, &self.x448_pk, &self.mlkem_ek_hash, &self.sig_pk)
    }

    /// Check that the claimed operator is the one the signing key and `pq_root` derive, that the
    /// quote binds exactly these keys, and that the quote verifies under `policy`.
    pub fn verify(&self, policy: &QuorumPolicy) -> Result<TeeVendor, QuorumError> {
        if OperatorId::derive(&self.sig_pk, &self.pq_root) != self.operator {
            return Err(QuorumError::OperatorNotBound);
        }
        if self.binding() != self.quote.ephemeral_shard_pubkey {
            return Err(QuorumError::KeyNotBound);
        }
        policy.verify_quote(&self.quote)
    }
}

/// One shard's signed evidence in a receipt: its dealing-check answer and one Merkle-proved
/// coefficient of its reply.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BlamePoint {
    pub signer: AttestedSigner,
    pub alpha: u64,
    /// Fresh CSPRNG nonce contributed by this shard during `HELLO`, combined with the receipt's
    /// `session_nonce` (`client_nonce`) via [`derive_shard_session_nonce`].
    pub shard_nonce: [u8; 32],
    pub certify: [u64; CERTIFY_PROBES],
    pub certify_sig: Ed448Signature,
    pub reply_root: [u8; 32],
    pub reply_sig: Ed448Signature,
    /// The Merkle leaf holding the receipt's coordinate, and its path.
    pub leaf: Vec<u64>,
    pub path: Vec<[u8; 32]>,
}

impl BlamePoint {
    /// Cut the leaf around `coordinate` out of a full signed reply.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        signer: AttestedSigner,
        alpha: u64,
        shard_nonce: [u8; 32],
        certify: [u64; CERTIFY_PROBES],
        certify_sig: Ed448Signature,
        reply: &[u64],
        reply_root: [u8; 32],
        reply_sig: Ed448Signature,
        coordinate: usize,
    ) -> Self {
        let leaf = coordinate / MERKLE_LEAF;
        let end = ((leaf + 1) * MERKLE_LEAF).min(reply.len());
        Self {
            signer,
            alpha,
            shard_nonce,
            certify,
            certify_sig,
            reply_root,
            reply_sig,
            leaf: reply[leaf * MERKLE_LEAF..end].to_vec(),
            path: merkle_path(reply, leaf),
        }
    }

    fn value(&self, coordinate: u64) -> u64 {
        self.leaf[coordinate as usize % MERKLE_LEAF]
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum BlameError {
    #[error("receipt is for (t, e) = ({0}, {1}), not the deployed quorum")]
    ConfigMismatch(usize, usize),
    #[error("{have} witnesses, {need} required")]
    TooFewWitnesses { have: usize, need: usize },
    #[error("two points from one shard or one evaluation point")]
    DuplicateShard,
    #[error("signer attestation: {0}")]
    Attestation(QuorumError),
    #[error("signature of the shard at alpha {0} does not verify")]
    BadSignature(u64),
    #[error("coefficient proof of the shard at alpha {0} does not verify")]
    BadMerkleProof(u64),
    #[error("request and dealing check are for different sessions, or a body is malformed")]
    SessionMismatch,
    #[error("the signed dealing check is not one degree-t sharing: the dealer, not the shard, is at fault")]
    DealingInconsistent,
    #[error("the witnesses do not agree on one degree-t polynomial")]
    WitnessesDisagree,
    #[error("the accused value lies on the witnesses' polynomial")]
    AccusedConsistent,
}

/// Proof, checkable by anyone holding the vendor roots and the binary allowlist, that the accused
/// shard signed a reply coefficient off the polynomial that `t + 1 + e` other attested shards
/// signed. With at most `e` Byzantine shards, at least `t + 1` witnesses are honest and fix the
/// correct polynomial; the signed dealing check shows every involved share came from one
/// degree-`t` dealing, so an honest shard's value would have been on it.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ShardBlameReceipt {
    pub session_nonce: [u8; 32],
    pub threshold_t: usize,
    pub max_byzantine_e: usize,
    pub certify_round: u32,
    pub certify_body: Vec<u8>,
    pub round: u32,
    pub op: u8,
    /// The request body; its first four bytes are the session id.
    pub request_body: Vec<u8>,
    pub count: u64,
    pub coordinate: u64,
    pub accused: BlamePoint,
    pub witnesses: Vec<BlamePoint>,
}

/// Whether every `(xs[j], ys[j])` lies on one polynomial of degree `<= t`; returns it if so.
fn on_one_poly(xs: &[u64], ys: &[u64], t: usize) -> Option<Vec<u64>> {
    if xs.len() < t + 1 {
        return None;
    }
    let p = poly_interp_mod(&xs[..=t], &ys[..=t], Q_STREAM);
    xs.iter().zip(ys).all(|(&x, &y)| poly_eval_mod(&p, x, Q_STREAM) == y).then_some(p)
}

impl ShardBlameReceipt {
    /// Check the receipt against the deployed quorum shape and the pinned roots. Returns the
    /// accused shard's staked operator and vendor.
    pub fn verify(
        &self,
        cfg: &QuorumConfig,
        anchors: &TrustAnchors,
        allowed_binaries: &BTreeSet<[u8; 48]>,
        time: VerifyTime,
    ) -> Result<(OperatorId, TeeVendor), BlameError> {
        cfg.validate().map_err(BlameError::Attestation)?;
        let (t, e) = (cfg.threshold_t, cfg.max_byzantine_e);
        if (self.threshold_t, self.max_byzantine_e) != (t, e) {
            return Err(BlameError::ConfigMismatch(self.threshold_t, self.max_byzantine_e));
        }
        if self.witnesses.len() < t + 1 + e {
            return Err(BlameError::TooFewWitnesses { have: self.witnesses.len(), need: t + 1 + e });
        }
        if self.witnesses.len() >= MAX_SHARDS {
            return Err(BlameError::DuplicateShard);
        }
        let points: Vec<&BlamePoint> = std::iter::once(&self.accused).chain(&self.witnesses).collect();
        let alphas: BTreeSet<u64> = points.iter().map(|p| p.alpha).collect();
        let keys: BTreeSet<Ed448VerifyingKey> = points.iter().map(|p| p.signer.sig_pk).collect();
        let operators: BTreeSet<OperatorId> = points.iter().map(|p| p.signer.operator).collect();
        if alphas.len() != points.len()
            || keys.len() != points.len()
            || operators.len() != points.len()
            || alphas.iter().any(|&a| a == 0 || a >= Q_STREAM)
        {
            return Err(BlameError::DuplicateShard);
        }
        let session = |b: &[u8]| b.get(..4).map(|s| u32::from_le_bytes(s.try_into().expect("4")));
        let roots = match (parse_certify_body(&self.certify_body), session(&self.request_body)) {
            (Some((id, _, _, roots)), Some(rid))
                if id == rid
                    && self.op != OP_CERTIFY
                    && self.round > self.certify_round
                    && self.count > 0
                    && self.coordinate < self.count =>
            {
                roots
            }
            _ => return Err(BlameError::SessionMismatch),
        };
        let mut accused_vendor = None;
        let mut per_silicon: BTreeMap<TeeVendor, usize> = BTreeMap::new();
        let certify_digest = request_digest(OP_CERTIFY, &self.certify_body);
        let reply_digest = request_digest(self.op, &self.request_body);
        let leaf = (self.coordinate as usize) / MERKLE_LEAF;
        let leaf_offset = (self.coordinate as usize) % MERKLE_LEAF;
        for p in &points {
            let shard_session_nonce =
                derive_shard_session_nonce(&self.session_nonce, &p.shard_nonce, &p.signer.operator);
            let policy = QuorumPolicy {
                anchors: anchors.clone(),
                allowed_binaries: allowed_binaries.clone(),
                min_distinct_vendors: 0,
                session_nonce: shard_session_nonce,
                time,
            };
            let vendor = p.signer.verify(&policy).map_err(BlameError::Attestation)?;
            accused_vendor.get_or_insert(vendor);
            let have = per_silicon.entry(vendor).and_modify(|c| *c += 1).or_insert(1);
            if *have > cfg.max_per_silicon {
                return Err(BlameError::Attestation(QuorumError::SiliconOverCap {
                    vendor,
                    have: *have,
                    cap: cfg.max_per_silicon,
                }));
            }
            let certify = ReplyHeader {
                session_nonce: shard_session_nonce,
                alpha: p.alpha,
                round: self.certify_round,
                op: OP_CERTIFY,
                request_digest: certify_digest,
                count: CERTIFY_PROBES as u64,
                payload_root: payload_root(&p.certify),
            };
            let reply = ReplyHeader {
                session_nonce: shard_session_nonce,
                alpha: p.alpha,
                round: self.round,
                op: self.op,
                request_digest: reply_digest,
                count: self.count,
                payload_root: p.reply_root,
            };
            if !certify.verify(&p.signer, &p.certify_sig) || !reply.verify(&p.signer, &p.reply_sig) {
                return Err(BlameError::BadSignature(p.alpha));
            }
            if p.leaf.len() <= leaf_offset
                || p.leaf.iter().any(|&v| v >= Q_STREAM)
                || !merkle_verify(&p.reply_root, self.count, leaf, &p.leaf, &p.path)
            {
                return Err(BlameError::BadMerkleProof(p.alpha));
            }
            if p.certify.iter().any(|&v| v >= Q_STREAM)
                || !roots.iter().any(|&(a, _, sn)| a == p.alpha && sn == p.shard_nonce)
            {
                return Err(BlameError::DealingInconsistent);
            }
        }
        let xs: Vec<u64> = points.iter().map(|p| p.alpha).collect();
        for k in 0..CERTIFY_PROBES {
            let ys: Vec<u64> = points.iter().map(|p| p.certify[k]).collect();
            if on_one_poly(&xs, &ys, t).is_none() {
                return Err(BlameError::DealingInconsistent);
            }
        }
        let wy: Vec<u64> = self.witnesses.iter().map(|p| p.value(self.coordinate)).collect();
        let poly = on_one_poly(&xs[1..], &wy, t).ok_or(BlameError::WitnessesDisagree)?;
        if poly_eval_mod(&poly, self.accused.alpha, Q_STREAM) == self.accused.value(self.coordinate) {
            return Err(BlameError::AccusedConsistent);
        }
        Ok((self.accused.signer.operator, accused_vendor.expect("the accused point")))
    }
}

/// Magic of a [`ShardBlameReceipt`]'s canonical encoding (the `aux_evidence` of its envelope).
pub const BLAME_RECEIPT_MAGIC: [u8; 8] = *b"DRGQBLM1";
/// The largest evidence part accepted in a shard quote or receipt. Real documents are a few KiB.
pub const MAX_EVIDENCE_PART: usize = 64 * 1024;
/// The longest Merkle path a receipt may carry.
const MAX_RECEIPT_PATH: usize = 64;

/// `vendor tag || (u32 LE length || part)*`: the vendor-native evidence of a shard quote.
pub fn encode_evidence(e: &Evidence, out: &mut Vec<u8>) {
    let part = |out: &mut Vec<u8>, b: &[u8]| {
        out.extend_from_slice(&(b.len() as u32).to_le_bytes());
        out.extend_from_slice(b);
    };
    match e {
        Evidence::Nitro(doc) => {
            out.push(TeeVendor::AwsNitro as u8);
            part(out, doc);
        }
        Evidence::SevSnp { report, vcek, ask, ark } => {
            out.push(TeeVendor::AmdSevSnp as u8);
            for p in [report, vcek, ask, ark] {
                part(out, p);
            }
        }
        Evidence::Tdx(q) => {
            out.push(TeeVendor::IntelTdx as u8);
            part(out, q);
        }
    }
}

/// A bounds-checked cursor over untrusted bytes.
pub(crate) struct Cursor<'a>(pub(crate) &'a [u8]);

impl<'a> Cursor<'a> {
    pub(crate) fn take(&mut self, n: usize) -> Option<&'a [u8]> {
        if self.0.len() < n {
            return None;
        }
        let (h, t) = self.0.split_at(n);
        self.0 = t;
        Some(h)
    }

    pub(crate) fn array<const N: usize>(&mut self) -> Option<[u8; N]> {
        self.take(N).map(|b| b.try_into().expect("N"))
    }

    pub(crate) fn u32(&mut self) -> Option<u32> {
        self.array().map(u32::from_le_bytes)
    }

    pub(crate) fn u64(&mut self) -> Option<u64> {
        self.array().map(u64::from_le_bytes)
    }

    fn bytes(&mut self, max: usize) -> Option<Vec<u8>> {
        let n = self.u32()? as usize;
        (n <= max).then_some(())?;
        self.take(n).map(<[u8]>::to_vec)
    }
}

/// Inverse of [`encode_evidence`]; rejects unknown vendors and parts over [`MAX_EVIDENCE_PART`].
pub(crate) fn decode_evidence(src: &mut Cursor<'_>) -> Option<Evidence> {
    let vendor = src.take(1)?[0];
    Some(match vendor {
        1 => Evidence::SevSnp {
            report: src.bytes(MAX_EVIDENCE_PART)?,
            vcek: src.bytes(MAX_EVIDENCE_PART)?,
            ask: src.bytes(MAX_EVIDENCE_PART)?,
            ark: src.bytes(MAX_EVIDENCE_PART)?,
        },
        2 => Evidence::Tdx(src.bytes(MAX_EVIDENCE_PART)?),
        3 => Evidence::Nitro(src.bytes(MAX_EVIDENCE_PART)?),
        _ => return None,
    })
}

impl AttestedSigner {
    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(self.operator.as_bytes());
        out.extend_from_slice(&self.pq_root);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(self.x448_pk.as_bytes());
        out.extend_from_slice(&self.mlkem_ek_hash);
        out.extend_from_slice(self.sig_pk.as_bytes());
        out.extend_from_slice(&self.quote.ephemeral_shard_pubkey);
        encode_evidence(&self.quote.evidence, out);
    }

    fn decode(src: &mut Cursor<'_>) -> Option<Self> {
        let operator = OperatorId(src.array()?);
        let pq_root = src.array()?;
        let epoch = src.u64()?;
        let x448_pk = X448Public(src.array()?);
        let mlkem_ek_hash = src.array()?;
        let sig_pk = Ed448VerifyingKey::from_bytes(src.array()?).ok()?;
        let ephemeral_shard_pubkey = src.array()?;
        let evidence = decode_evidence(src)?;
        Some(Self {
            quote: ShardQuote { ephemeral_shard_pubkey, evidence },
            operator,
            pq_root,
            epoch,
            x448_pk,
            mlkem_ek_hash,
            sig_pk,
        })
    }
}

impl BlamePoint {
    fn encode(&self, out: &mut Vec<u8>) {
        self.signer.encode(out);
        out.extend_from_slice(&self.alpha.to_le_bytes());
        out.extend_from_slice(&self.shard_nonce);
        for v in self.certify {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(self.certify_sig.as_bytes());
        out.extend_from_slice(&self.reply_root);
        out.extend_from_slice(self.reply_sig.as_bytes());
        out.extend_from_slice(&(self.leaf.len() as u32).to_le_bytes());
        for v in &self.leaf {
            out.extend_from_slice(&v.to_le_bytes());
        }
        out.extend_from_slice(&(self.path.len() as u32).to_le_bytes());
        for h in &self.path {
            out.extend_from_slice(h);
        }
    }

    fn decode(src: &mut Cursor<'_>) -> Option<Self> {
        let signer = AttestedSigner::decode(src)?;
        let alpha = src.u64()?;
        let shard_nonce = src.array()?;
        let mut certify = [0u64; CERTIFY_PROBES];
        for c in &mut certify {
            *c = src.u64()?;
        }
        let certify_sig = Ed448Signature(src.array()?);
        let reply_root = src.array()?;
        let reply_sig = Ed448Signature(src.array()?);
        let leaf_len = src.u32()? as usize;
        (leaf_len <= MERKLE_LEAF).then_some(())?;
        let leaf = (0..leaf_len).map(|_| src.u64()).collect::<Option<Vec<_>>>()?;
        let path_len = src.u32()? as usize;
        (path_len <= MAX_RECEIPT_PATH).then_some(())?;
        let path = (0..path_len).map(|_| src.array()).collect::<Option<Vec<_>>>()?;
        Some(Self { signer, alpha, shard_nonce, certify, certify_sig, reply_root, reply_sig, leaf, path })
    }
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum FraudEnvelopeError {
    #[error("envelope signature or operator binding: {0:?}")]
    Envelope(dregg_id::IdError),
    #[error("envelope is not a single CorruptQuorumShard statement")]
    WrongKind,
    #[error("aux evidence is not a canonical shard blame receipt")]
    MalformedReceipt,
    #[error("envelope statement, key or signature is not the receipt's accused reply")]
    NotTheAccusedReply,
    #[error("blame receipt: {0}")]
    Receipt(BlameError),
}

impl ShardBlameReceipt {
    /// Canonical encoding: [`BLAME_RECEIPT_MAGIC`], the session fields, then the accused point
    /// followed by every witness point.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&BLAME_RECEIPT_MAGIC);
        out.extend_from_slice(&self.session_nonce);
        out.extend_from_slice(&(self.threshold_t as u32).to_le_bytes());
        out.extend_from_slice(&(self.max_byzantine_e as u32).to_le_bytes());
        out.extend_from_slice(&self.certify_round.to_le_bytes());
        out.extend_from_slice(&(self.certify_body.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.certify_body);
        out.extend_from_slice(&self.round.to_le_bytes());
        out.push(self.op);
        out.extend_from_slice(&(self.request_body.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.request_body);
        out.extend_from_slice(&self.count.to_le_bytes());
        out.extend_from_slice(&self.coordinate.to_le_bytes());
        out.extend_from_slice(&((self.witnesses.len() + 1) as u32).to_le_bytes());
        for p in std::iter::once(&self.accused).chain(&self.witnesses) {
            p.encode(&mut out);
        }
        out
    }

    /// Inverse of [`Self::to_bytes`]; rejects trailing bytes and oversized fields.
    pub fn from_bytes(bytes: &[u8]) -> Option<Self> {
        let mut src = Cursor(bytes);
        (src.array()? == BLAME_RECEIPT_MAGIC).then_some(())?;
        let session_nonce = src.array()?;
        let threshold_t = src.u32()? as usize;
        let max_byzantine_e = src.u32()? as usize;
        let certify_round = src.u32()?;
        let certify_body = src.bytes(bytes.len())?;
        let round = src.u32()?;
        let op = src.take(1)?[0];
        let request_body = src.bytes(bytes.len())?;
        let count = src.u64()?;
        let coordinate = src.u64()?;
        let n = src.u32()? as usize;
        (1..=MAX_SHARDS).contains(&n).then_some(())?;
        let accused = BlamePoint::decode(&mut src)?;
        let witnesses = (1..n).map(|_| BlamePoint::decode(&mut src)).collect::<Option<Vec<_>>>()?;
        src.0.is_empty().then_some(Self {
            session_nonce,
            threshold_t,
            max_byzantine_e,
            certify_round,
            certify_body,
            round,
            op,
            request_body,
            count,
            coordinate,
            accused,
            witnesses,
        })
    }

    /// The accused shard's signed reply, as the slashable statement it was signed as.
    pub fn accused_statement(&self) -> FraudStatement {
        let accused_session_nonce = derive_shard_session_nonce(
            &self.session_nonce,
            &self.accused.shard_nonce,
            &self.accused.signer.operator,
        );
        ReplyHeader {
            session_nonce: accused_session_nonce,
            alpha: self.accused.alpha,
            round: self.round,
            op: self.op,
            request_digest: request_digest(self.op, &self.request_body),
            count: self.count,
            payload_root: self.accused.reply_root,
        }
        .statement(self.accused.signer.epoch, &self.accused.signer.operator)
    }

    /// The `CorruptQuorumShard` fraud proof that slashes the accused shard's operator.
    ///
    /// Who signs what: the accused never signs an admission. Every computed reply a shard returns
    /// is already signed, under its staked Ed448 key, as a `CorruptQuorumShard` [`FraudStatement`]
    /// committing to that reply ([`ReplyHeader::statement`]). The envelope's `stmt_a` / `sig_a`
    /// is that commitment for the reply the receipt convicts, so [`FraudProofEnvelope::verify`]
    /// establishes attribution: the bonded operator `stmt_a.accused_operator` signed exactly this
    /// reply. It does not establish guilt, because an honest reply carries an equally valid
    /// statement. Guilt is the receipt itself, carried in `aux_evidence`: `t + 1 + e` attested
    /// witnesses fix the codeword, the signed dealing check clears the dealer, and the accused's
    /// Merkle-opened coefficient is off it. A slasher must therefore accept a `CorruptQuorumShard`
    /// envelope only through [`verify_quorum_shard_fraud`], never on `FraudProofEnvelope::verify`
    /// alone. Equivocation is not used: an honest client never sees two replies for one round,
    /// and a lying shard need not equivocate to lie.
    pub fn to_fraud_envelope(&self) -> FraudProofEnvelope {
        FraudProofEnvelope {
            accused_pk: self.accused.signer.sig_pk,
            pq_root: self.accused.signer.pq_root,
            stmt_a: self.accused_statement(),
            sig_a: self.accused.reply_sig,
            equivocation_b: None,
            aux_evidence: self.to_bytes(),
        }
    }
}

/// Full check of a `CorruptQuorumShard` envelope: the envelope's attribution
/// ([`FraudProofEnvelope::verify`]), that its `aux_evidence` is a [`ShardBlameReceipt`] whose
/// accused reply is exactly the envelope's signed statement, and that the receipt convicts under
/// the deployed quorum shape and pins. Returns the slashed operator and its vendor.
pub fn verify_quorum_shard_fraud(
    env: &FraudProofEnvelope,
    cfg: &QuorumConfig,
    anchors: &TrustAnchors,
    allowed_binaries: &BTreeSet<[u8; 48]>,
    time: VerifyTime,
) -> Result<(OperatorId, TeeVendor), FraudEnvelopeError> {
    env.verify().map_err(FraudEnvelopeError::Envelope)?;
    if env.stmt_a.kind != FraudKind::CorruptQuorumShard || env.equivocation_b.is_some() {
        return Err(FraudEnvelopeError::WrongKind);
    }
    let rc = ShardBlameReceipt::from_bytes(&env.aux_evidence).ok_or(FraudEnvelopeError::MalformedReceipt)?;
    let accused = &rc.accused.signer;
    if env.accused_pk != accused.sig_pk
        || env.pq_root != accused.pq_root
        || env.stmt_a != rc.accused_statement()
        || env.sig_a != rc.accused.reply_sig
    {
        return Err(FraudEnvelopeError::NotTheAccusedReply);
    }
    rc.verify(cfg, anchors, allowed_binaries, time).map_err(FraudEnvelopeError::Receipt)
}

// ---------------------------------------------------------------------------------------------
// Threshold Freivalds sketch: Shamir-shared probes, one image share per shard
// ---------------------------------------------------------------------------------------------

/// Residues in one shard's sketch reply: `tau x K` scan images then `tau x ell x n` packing images.
pub fn sketch_image_len(lp: &StreamLayerParams) -> usize {
    STREAM_SKETCH_TAU * (lp.k + lp.params.ell * lp.params.n)
}

/// Enclave side: the images `(u, c)` of the probe share `probes` (`tau x n_cols`, flat), flat in
/// the [`sketch_image_len`] layout. Linear in the probes, so the replies are a degree-`t` codeword.
pub fn shard_sketch_images(lp: &StreamLayerParams, w: &IntWeight, probes: &[u64]) -> Result<Vec<u64>, QuorumError> {
    if probes.len() != STREAM_SKETCH_TAU * lp.n_cols {
        return Err(QuorumError::InvalidSketch("probe share shape".into()));
    }
    let rows: Vec<Vec<u64>> = probes.chunks_exact(lp.n_cols).map(<[u64]>::to_vec).collect();
    let (u, c) = DirectStreamSketch::probe_images(lp, w, &rows)
        .map_err(|e| QuorumError::InvalidSketch(format!("{e:?}")))?;
    let mut out = Vec::with_capacity(sketch_image_len(lp));
    u.iter().for_each(|r| out.extend_from_slice(r));
    c.iter().flatten().for_each(|r| out.extend_from_slice(r));
    Ok(out)
}

/// Client-private Freivalds sketch assembled from the quorum: probes the client drew and shared,
/// images decoded from the shards. No coalition of `t` shards knows the probes. Retires on the
/// first failed check, so a miner gets one blind shot (no oracle retries).
pub struct QuorumSketch {
    params: StreamParams,
    layer: u64,
    k: usize,
    n_cols: usize,
    rho: Vec<Vec<u64>>,
    u: Vec<Vec<u64>>,
    c: Vec<Vec<Vec<u64>>>,
    retired: AtomicBool,
}

fn dot_q_vec(a: &[u64], b: &[u64]) -> u64 {
    let mut acc = 0u64;
    for (ca, cb) in a.chunks(1 << 11).zip(b.chunks(1 << 11)) {
        let s: u128 = ca.iter().zip(cb).map(|(&x, &y)| x as u128 * y as u128).sum();
        acc = add_q(acc, (s % Q_STREAM as u128) as u64);
    }
    acc
}

fn dot_q_signed_vec(u: &[u64], b: &[i64]) -> u64 {
    let mut acc = 0u64;
    for (cu, cb) in u.chunks(1 << 11).zip(b.chunks(1 << 11)) {
        let s: i128 = cu.iter().zip(cb).map(|(&x, &y)| x as i128 * y as i128).sum();
        acc = add_q(acc, s.rem_euclid(Q_STREAM as i128) as u64);
    }
    acc
}

impl QuorumSketch {
    /// `rho` is `tau x n_cols`, `images` the decoded [`sketch_image_len`] residues.
    pub fn assemble(lp: &StreamLayerParams, rho: Vec<Vec<u64>>, images: &[u64]) -> Result<Self, QuorumError> {
        let (k, ell, n) = (lp.k, lp.params.ell, lp.params.n);
        if rho.len() != STREAM_SKETCH_TAU || rho.iter().any(|r| r.len() != lp.n_cols) || images.len() != sketch_image_len(lp) {
            return Err(QuorumError::InvalidSketch("shape".into()));
        }
        let (u_flat, c_flat) = images.split_at(STREAM_SKETCH_TAU * k);
        let u = u_flat.chunks_exact(k).map(<[u64]>::to_vec).collect();
        let c = c_flat
            .chunks_exact(ell * n)
            .map(|t| t.chunks_exact(n).map(<[u64]>::to_vec).collect())
            .collect();
        Ok(Self { params: lp.params, layer: lp.layer, k, n_cols: lp.n_cols, rho, u, c, retired: AtomicBool::new(false) })
    }

    pub fn is_retired(&self) -> bool {
        self.retired.load(Ordering::SeqCst)
    }

    pub fn probes(&self) -> &[Vec<u64>] {
        &self.rho
    }

    /// `<rho_t, b*> == <u_t, B_in> + <c_t, ksk_b> mod Q_STREAM` for every probe, on one row.
    pub fn verify_row(&self, lp: &StreamLayerParams, b_in: &[i64], b_star: &[u64], ksk: &KskUpload) -> bool {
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

    const VENDORS3: [TeeVendor; 3] = [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro];

    fn ternary(seed: u8) -> Vec<i8> {
        let mut next = seeded_words(&[seed]);
        (0..RING_N).map(|_| (next() % 3) as i8 - 1).collect()
    }

    fn poly(seed: u8) -> Vec<u64> {
        let mut next = seeded_words(&[b'a', seed]);
        (0..RING_N).map(|_| uniform_q(&mut next)).collect()
    }

    /// `N` domains round-robin over the three vendors, `per` shards per operator.
    fn domains(n: usize, per: usize) -> Vec<ShardDomain> {
        (0..n).map(|i| ShardDomain { vendor: VENDORS3[i % 3], operator: format!("op{}", i / (3 * per)) }).collect()
    }

    #[test]
    fn config_requires_redundancy_and_caps_within_the_threshold() {
        assert!(QuorumConfig::new(1, 4, 1).is_ok(), "(t = 1, N = 4)");
        assert!(QuorumConfig::new(1, 5, 1).is_ok(), "(t = 1, N = 5)");
        let big = QuorumConfig::new(7, 20, 4).unwrap();
        assert_eq!((big.round_quorum(), big.min_replies(), big.max_per_vendor), (16, 12, 3));
        assert!(matches!(QuorumConfig::new(1, 3, 1), Err(QuorumError::BadConfig(_))), "N < t + 1 + 2e");
        assert!(matches!(QuorumConfig::new(2, 9, 0), Err(QuorumError::BadConfig(_))), "e = 0 cannot catch a liar");
        assert!(matches!(QuorumConfig::new(0, 9, 1), Err(QuorumError::BadConfig(_))));
        let mut c = QuorumConfig::new(4, 13, 3).unwrap();
        assert_eq!(c.max_per_vendor, 2);
        c.max_per_vendor = 5;
        assert!(c.validate().is_err(), "a domain may never hold more than t shares");
    }

    #[test]
    fn diversity_caps_domains_and_silicon_and_says_when_a_vendor_break_is_fatal() {
        let mut cfg = QuorumConfig::new(4, 13, 3).unwrap();
        // Thirteen shards on three silicon vendors put five on one of them.
        assert!(matches!(check_diversity(&cfg, &domains(13, 1)), Err(QuorumError::SiliconOverCap { have: 5, cap: 4, .. })));
        cfg.max_per_silicon = 5;
        assert!(!cfg.silicon_break_safe());
        check_diversity(&cfg, &domains(13, 1)).unwrap();
        let mut crowded = domains(13, 1);
        crowded[3].operator = "op0".into();
        crowded[6].operator = "op0".into();
        assert!(matches!(check_diversity(&cfg, &crowded), Err(QuorumError::DomainOverCap { have: 3, cap: 2, .. })));
        let safe = QuorumConfig::new(4, 12, 3).map(|c| QuorumConfig { max_per_silicon: 4, ..c }).unwrap();
        assert!(safe.silicon_break_safe());
        check_diversity(&safe, &domains(12, 1)).unwrap();
    }

    #[test]
    fn any_t_plus_one_shares_open_and_any_t_shards_learn_nothing() {
        let cfg = QuorumConfig { max_per_silicon: 5, ..QuorumConfig::new(4, 13, 3).unwrap() };
        let s = lift_ternary(&ternary(1)).unwrap();
        let shares = shamir_split(&s, &cfg, &mut seeded_words(b"deal")).unwrap();
        assert!(shares[0].iter().filter(|&&c| c > 1 && c < Q_STREAM - 1).count() > RING_N - 8, "shares are uniform");
        for pick in [[0usize, 1, 2, 3, 4], [8, 9, 10, 11, 12], [0, 3, 6, 9, 12]] {
            let xs: Vec<u64> = pick.iter().map(|&i| alpha(i)).collect();
            let ys: Vec<&[u64]> = pick.iter().map(|&i| shares[i].as_slice()).collect();
            assert_eq!(interpolate_at_zero(&xs, &ys), s);
        }
        let xs: Vec<u64> = (0..4).map(alpha).collect();
        let ys: Vec<&[u64]> = (0..4).map(|i| shares[i].as_slice()).collect();
        assert_ne!(interpolate_at_zero(&xs, &ys), s, "t shares do not open");

        // A whole domain (two shards) plus two more: four exposed shares, a perfect simulator.
        let dom = domains(13, 1);
        let broken = BTreeSet::from([dom[0].clone()]);
        let exposed = exposed_shards(&dom, &BTreeSet::new(), &broken, &BTreeSet::from([1, 2]));
        assert_eq!(exposed.len(), 3);
        let exposed = exposed_shards(&dom, &BTreeSet::new(), &broken, &BTreeSet::from([1, 2, 4]));
        assert_eq!(exposed, BTreeSet::from([0, 1, 2, 4]));
        assert!(privacy_holds(&cfg, &exposed));
        let other = lift_ternary(&ternary(2)).unwrap();
        let moved = retarget(&shares, &exposed, cfg.threshold_t, &s, &other).unwrap();
        for i in 0..13 {
            assert_eq!(moved[i] == shares[i], exposed.contains(&i), "shard {i}");
        }
        let xs: Vec<u64> = (5..10).map(alpha).collect();
        let ys: Vec<&[u64]> = (5..10).map(|i| moved[i].as_slice()).collect();
        assert_eq!(interpolate_at_zero(&xs, &ys), other, "the exposed view is a sharing of either secret");
        // A whole silicon vendor (five shards) is past the threshold.
        let silicon = exposed_shards(&dom, &BTreeSet::from([TeeVendor::AmdSevSnp]), &BTreeSet::new(), &BTreeSet::new());
        assert_eq!(silicon.len(), 5);
        assert!(!privacy_holds(&cfg, &silicon));
        assert!(retarget(&shares, &silicon, cfg.threshold_t, &s, &other).is_err());
    }

    /// Shares of `s` under `L`, with chosen liars adding `1` on chosen coordinates.
    fn replies(cfg: &QuorumConfig, s: &[u64], lies: &[(usize, Vec<usize>)]) -> Vec<Vec<u64>> {
        let mut sh = shamir_split(s, cfg, &mut seeded_words(b"replies")).unwrap();
        for (who, coords) in lies {
            for &c in coords {
                sh[*who][c] = add_q(sh[*who][c], 1 + *who as u64);
            }
        }
        sh
    }

    fn decode(cfg: &QuorumConfig, ys: &[Vec<u64>], who: &[usize]) -> Result<Decoded, QuorumError> {
        let xs: Vec<u64> = who.iter().map(|&i| alpha(i)).collect();
        let ys: Vec<&[u64]> = who.iter().map(|&i| ys[i].as_slice()).collect();
        decode_robust(&xs, &ys, cfg.threshold_t, cfg.max_byzantine_e, &mut seeded_words(b"rho"))
    }

    #[test]
    fn robust_decode_corrects_and_names_every_liar_in_one_pass() {
        let cfg = QuorumConfig { max_per_silicon: 5, ..QuorumConfig::new(4, 13, 3).unwrap() };
        let s = poly(9);
        let honest = replies(&cfg, &s, &[]);
        let all: Vec<usize> = (0..13).collect();
        let d = decode(&cfg, &honest, &all).unwrap();
        assert_eq!(d.value, s);
        assert!(d.convictions.is_empty());

        // Two dead (5, 11), three liars on disjoint, overlapping and full coordinate sets.
        let lies = vec![(2, vec![7]), (7, vec![7, 900, 2047]), (12, (0..RING_N).collect())];
        let ys = replies(&cfg, &s, &lies);
        let live: Vec<usize> = (0..13).filter(|i| ![5, 11].contains(i)).collect();
        assert_eq!(live.len(), cfg.round_quorum());
        let d = decode(&cfg, &ys, &live).unwrap();
        assert_eq!(d.value, s, "bit-exact through 2 dead and 3 liars");
        let named: BTreeSet<usize> = d.convictions.iter().map(|c| live[c.responder]).collect();
        assert_eq!(named, BTreeSet::from([2, 7, 12]));
        for c in &d.convictions {
            assert!(lies.iter().any(|(who, cs)| *who == live[c.responder] && cs.contains(&c.coordinate)));
        }

        // A fourth liar is past the bound: an error, never a wrong value.
        let ys = replies(&cfg, &s, &[(0, vec![3]), (1, vec![3]), (2, vec![3]), (3, vec![3])]);
        assert!(matches!(decode(&cfg, &ys, &live), Err(QuorumError::TooManyLiars { .. })));
        // Fewer than t + 1 + e replies cannot be trusted at all.
        assert!(matches!(decode(&cfg, &honest, &live[..7]), Err(QuorumError::TooFewReplies { have: 7, need: 8 })));
        // Between t + 1 + e and m replies a clean batch still opens.
        assert_eq!(decode(&cfg, &honest, &live[..8]).unwrap().value, s);
    }

    #[test]
    fn merkle_paths_prove_every_leaf_and_nothing_else() {
        for count in [0usize, 1, 63, 64, 65, 200, 1000] {
            let v: Vec<u64> = (0..count as u64).map(|x| x * 7 + 1).collect();
            let root = payload_root(&v);
            for leaf in 0..count.div_ceil(MERKLE_LEAF).max(1) {
                let chunk = &v[(leaf * MERKLE_LEAF).min(count)..((leaf + 1) * MERKLE_LEAF).min(count)];
                let path = merkle_path(&v, leaf);
                assert!(merkle_verify(&root, count as u64, leaf, chunk, &path), "{count} {leaf}");
                if !chunk.is_empty() {
                    let mut bad = chunk.to_vec();
                    bad[0] ^= 1;
                    assert!(!merkle_verify(&root, count as u64, leaf, &bad, &path));
                }
                assert!(!merkle_verify(&root, count as u64 + 64, leaf, chunk, &path));
            }
        }
    }

    struct Shard {
        signer: AttestedSigner,
        key: Ed448SigningKey,
        alpha: u64,
        shard_nonce: [u8; 32],
        session_nonce: [u8; 32],
    }

    const EPOCH: u64 = 17;

    /// A shard of operator `key` (with `pq_root = [pq; 32]`) on vendor `v`, quoted over its keys
    /// and its server-contributed `shard_nonce`.
    fn attested(
        r: &Rig,
        v: TeeVendor,
        key: &Ed448SigningKey,
        pq: u8,
        x: [u8; 56],
        ek: [u8; 32],
        shard_nonce: [u8; 32],
    ) -> (AttestedSigner, [u8; 32]) {
        let sig_pk = key.verifying_key();
        let pq_root = [pq; 32];
        let operator = OperatorId::derive(&sig_pk, &pq_root);
        let x448_pk = X448Public(x);
        let bind = shard_binding(&operator, EPOCH, &x448_pk, &ek, &sig_pk);
        let session_nonce = derive_shard_session_nonce(&r.nonce, &shard_nonce, &operator);
        let quote = ShardQuote {
            ephemeral_shard_pubkey: bind,
            evidence: r.evidence(v, r.binary, shard_report_data(&session_nonce, &bind)),
        };
        (
            AttestedSigner { quote, operator, pq_root, epoch: EPOCH, x448_pk, mlkem_ek_hash: ek, sig_pk },
            session_nonce,
        )
    }

    fn shards(r: &Rig, n: usize) -> Vec<Shard> {
        (0..n)
            .map(|i| {
                let key = Ed448SigningKey::from_seed([i as u8 + 1; 57]);
                let shard_nonce = [0x90u8.wrapping_add(i as u8); 32];
                let (signer, session_nonce) =
                    attested(r, VENDORS3[i % 3], &key, i as u8 + 100, [i as u8; 56], [0xEE; 32], shard_nonce);
                Shard { signer, key, alpha: alpha(i), shard_nonce, session_nonce }
            })
            .collect()
    }

    fn sign(sh: &Shard, round: u32, op: u8, body: &[u8], values: &[u64]) -> ([u8; 32], Ed448Signature) {
        let root = payload_root(values);
        let h = ReplyHeader {
            session_nonce: sh.session_nonce,
            alpha: sh.alpha,
            round,
            op,
            request_digest: request_digest(op, body),
            count: values.len() as u64,
            payload_root: root,
        };
        (root, h.sign(&sh.key, sh.signer.epoch, &sh.signer.operator))
    }

    /// A dealing of `s` to `n` shards, the dealing check, one `UNMASK`-like reply round with
    /// `liar` adding `1` at `coord`, and the receipt the client builds from it.
    fn receipt_fixture(r: &Rig, cfg: &QuorumConfig, liar: usize, coord: usize, frame: bool) -> ShardBlameReceipt {
        let n = cfg.total_n;
        let s = poly(4);
        let mut shares = shamir_split(&s, cfg, &mut seeded_words(b"rcpt")).unwrap();
        if frame {
            // A dealer that hands the accused a share off the polynomial; the shard commits to it.
            shares[liar][coord] = add_q(shares[liar][coord], 1);
        }
        let sh = shards(r, n);
        let roots: Vec<(u64, [u8; 32], [u8; 32])> = (0..n)
            .map(|i| (alpha(i), payload_root(&shares[i]), sh[i].shard_nonce))
            .collect();
        let cfg_digest = deal_config_digest(cfg.max_byzantine_e, b"fixture-header");
        let cbody = certify_body(77, RING_N as u64, &cfg_digest, &roots);
        let dealing_nonce = derive_dealing_nonce(&r.nonce, &cbody);
        let certs: Vec<([u64; 2], Ed448Signature)> = (0..n)
            .map(|i| {
                let v = certify_values(&dealing_nonce, &cbody, &shares[i]);
                (v, sign(&sh[i], 3, OP_CERTIFY, &cbody, &v).1)
            })
            .collect();
        let body = [77u32.to_le_bytes().as_slice(), &[9; 32]].concat();
        let mut out = shares;
        if !frame {
            out[liar][coord] = add_q(out[liar][coord], 5);
        }
        let signed: Vec<([u8; 32], Ed448Signature)> = (0..n).map(|i| sign(&sh[i], 4, 5, &body, &out[i])).collect();
        let point = |i: usize| {
            BlamePoint::new(
                sh[i].signer.clone(),
                sh[i].alpha,
                sh[i].shard_nonce,
                certs[i].0,
                certs[i].1,
                &out[i],
                signed[i].0,
                signed[i].1,
                coord,
            )
        };
        ShardBlameReceipt {
            session_nonce: r.nonce,
            threshold_t: cfg.threshold_t,
            max_byzantine_e: cfg.max_byzantine_e,
            certify_round: 3,
            certify_body: cbody,
            round: 4,
            op: 5,
            request_body: body,
            count: RING_N as u64,
            coordinate: coord as u64,
            accused: point(liar),
            witnesses: (0..n).filter(|&i| i != liar).take(cfg.min_replies()).map(point).collect(),
        }
    }

    #[test]
    fn blame_receipt_is_a_corrupt_quorum_shard_fraud_proof() {
        let r = Rig::new();
        let cfg = QuorumConfig { max_per_silicon: 5, ..QuorumConfig::new(4, 13, 3).unwrap() };
        let (anchors, allow, at) = (r.anchors(), BTreeSet::from([r.binary]), VerifyTime::at(test_rig::NOW));
        let rc = receipt_fixture(&r, &cfg, 6, 130, false);
        assert_eq!(ShardBlameReceipt::from_bytes(&rc.to_bytes()).as_ref(), Some(&rc));

        let env = rc.to_fraud_envelope();
        env.verify().unwrap();
        assert_eq!(env.stmt_a.kind, FraudKind::CorruptQuorumShard);
        assert_eq!(env.stmt_a.accused_operator, rc.accused.signer.operator);
        assert_eq!(env.stmt_a.epoch, EPOCH);
        assert_eq!(
            env.stmt_a.session_id,
            derive_shard_session_nonce(&r.nonce, &rc.accused.shard_nonce, &rc.accused.signer.operator)
        );
        let env = FraudProofEnvelope::from_bytes(&env.to_bytes()).unwrap();
        let slashed = verify_quorum_shard_fraud(&env, &cfg, &anchors, &allow, at).unwrap();
        assert_eq!(slashed, (rc.accused.signer.operator, VENDORS3[6 % 3]));

        // An honest shard's reply is just as validly signed: the envelope alone is attribution,
        // and only the receipt in `aux_evidence` convicts.
        let mut honest = rc.clone();
        std::mem::swap(&mut honest.accused, &mut honest.witnesses[0]);
        let framed = honest.to_fraud_envelope();
        framed.verify().unwrap();
        assert!(matches!(
            verify_quorum_shard_fraud(&framed, &cfg, &anchors, &allow, at),
            Err(FraudEnvelopeError::Receipt(BlameError::AccusedConsistent | BlameError::WitnessesDisagree))
        ));
        // The liar's signed statement cannot ride on a receipt about someone else's reply.
        let mut t = env.clone();
        t.aux_evidence = honest.to_bytes();
        assert_eq!(
            verify_quorum_shard_fraud(&t, &cfg, &anchors, &allow, at),
            Err(FraudEnvelopeError::NotTheAccusedReply)
        );
        let mut t = env.clone();
        t.aux_evidence.pop();
        assert_eq!(
            verify_quorum_shard_fraud(&t, &cfg, &anchors, &allow, at),
            Err(FraudEnvelopeError::MalformedReceipt)
        );
        let mut t = env.clone();
        t.sig_a.0[3] ^= 1;
        assert!(matches!(
            verify_quorum_shard_fraud(&t, &cfg, &anchors, &allow, at),
            Err(FraudEnvelopeError::Envelope(_))
        ));
        let mut t = env.clone();
        t.pq_root[0] ^= 1;
        assert!(matches!(
            verify_quorum_shard_fraud(&t, &cfg, &anchors, &allow, at),
            Err(FraudEnvelopeError::Envelope(_))
        ));
    }

    #[test]
    fn blame_receipts_convince_a_third_party_and_cannot_frame_an_honest_shard() {
        let r = Rig::new();
        let cfg = QuorumConfig { max_per_silicon: 5, ..QuorumConfig::new(4, 13, 3).unwrap() };
        let (anchors, allow, at) = (r.anchors(), BTreeSet::from([r.binary]), VerifyTime::at(test_rig::NOW));
        let rc = receipt_fixture(&r, &cfg, 6, 130, false);
        let (op, vendor) = rc.verify(&cfg, &anchors, &allow, at).unwrap();
        assert_eq!((op, vendor), (rc.accused.signer.operator, VENDORS3[6 % 3]));

        // An honest shard swapped in as the accused is on the polynomial.
        let mut honest = rc.clone();
        std::mem::swap(&mut honest.accused, &mut honest.witnesses[0]);
        assert!(matches!(
            honest.verify(&cfg, &anchors, &allow, at),
            Err(BlameError::AccusedConsistent | BlameError::WitnessesDisagree)
        ));
        // A dealer that framed a shard with a bad share fails its own dealing check.
        let framed = receipt_fixture(&r, &cfg, 6, 130, true);
        assert_eq!(framed.verify(&cfg, &anchors, &allow, at), Err(BlameError::DealingInconsistent));

        let mut t = rc.clone();
        t.witnesses.pop();
        assert!(matches!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::TooFewWitnesses { .. })));
        let mut t = rc.clone();
        t.accused.leaf[130 % MERKLE_LEAF] ^= 1;
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::BadMerkleProof(rc.accused.alpha)));
        let mut t = rc.clone();
        t.accused.alpha = 99;
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::BadSignature(99)), "alpha is signed");
        let mut t = rc.clone();
        t.round += 1;
        assert!(matches!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::BadSignature(_))));
        let mut t = rc.clone();
        t.witnesses[2] = t.witnesses[1].clone();
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::DuplicateShard));
        let mut t = rc.clone();
        t.accused.signer.sig_pk = t.witnesses[0].signer.sig_pk;
        assert!(t.verify(&cfg, &anchors, &allow, at).is_err());
        let mut t = rc.clone();
        t.witnesses[0].signer.mlkem_ek_hash[0] ^= 1;
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::Attestation(QuorumError::KeyNotBound)));
        // Each bound field is load-bearing: another operator, epoch or X448 key breaks the quote.
        let mut t = rc.clone();
        t.witnesses[0].signer.x448_pk.0[0] ^= 1;
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::Attestation(QuorumError::KeyNotBound)));
        let mut t = rc.clone();
        t.witnesses[0].signer.epoch += 1;
        assert!(t.verify(&cfg, &anchors, &allow, at).is_err());
        // Claiming an operator id the key and pq root do not derive is refused.
        let mut t = rc.clone();
        t.accused.signer.operator = OperatorId([0xAB; 32]);
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::Attestation(QuorumError::OperatorNotBound)));
        let mut t = rc.clone();
        t.accused.signer.pq_root[0] ^= 1;
        assert_eq!(t.verify(&cfg, &anchors, &allow, at), Err(BlameError::Attestation(QuorumError::OperatorNotBound)));
        assert!(matches!(
            rc.verify(&cfg, &Rig::new().anchors(), &allow, at),
            Err(BlameError::Attestation(QuorumError::Evidence { .. }))
        ));
        let other = QuorumConfig::new(3, 13, 3).unwrap();
        assert_eq!(rc.verify(&other, &anchors, &allow, at), Err(BlameError::ConfigMismatch(4, 3)));
    }

    #[test]
    fn reply_masks_are_shares_of_the_client_mask_and_hide_what_receipts_open() {
        let e = 3;
        let cfg = QuorumConfig::new(2, 9, e).unwrap();
        let mut next = seeded_words(b"pads");
        let pads: Vec<u64> = (0..MERKLE_LEAF * e).map(|_| uniform_q(&mut next)).collect();
        let shares = shamir_split(&pads, &cfg, &mut next).unwrap();
        let (nonce, digest) = ([1u8; 32], [2u8; 32]);
        let masks: Vec<Vec<u64>> = shares.iter().map(|w| reply_mask(&nonce, 7, &digest, w, 300)).collect();
        let xs: Vec<u64> = (0..3).map(alpha).collect();
        let ys: Vec<&[u64]> = (0..3).map(|i| masks[i].as_slice()).collect();
        let client = reply_mask(&nonce, 7, &digest, &pads, 300);
        assert_eq!(interpolate_at_zero(&xs, &ys), client, "shard masks are a degree-t sharing of the client's");
        for c in [0usize, 65, 299] {
            let h = mask_coefficients(&nonce, 7, &digest, e, c);
            let w = &pads[(c % MERKLE_LEAF) * e..][..e];
            let direct = h.iter().zip(w).fold(0u64, |a, (&x, &y)| add_q(a, mul_q(x, y)));
            assert_eq!(direct, client[c]);
        }
        // e receipts (three requests) opening the same offset: the e x e coefficient matrix is
        // invertible, so the e opened masks are uniform and independent of the secret.
        let rows: Vec<Vec<u64>> = (0..e as u32).map(|q| mask_coefficients(&nonce, q, &digest, e, 5 + 64 * q as usize)).collect();
        let det = {
            let m = &rows;
            let minor = |a: usize, b: usize, c: usize, d: usize| sub_q(mul_q(m[1][a], m[2][b]), mul_q(m[1][c], m[2][d]));
            let t0 = mul_q(m[0][0], minor(1, 2, 2, 1));
            let t1 = mul_q(m[0][1], minor(0, 2, 2, 0));
            let t2 = mul_q(m[0][2], minor(0, 1, 1, 0));
            add_q(sub_q(t0, t1), t2)
        };
        assert_ne!(det, 0);
    }

    /// Solve `M x = b` over `F_Q` for square invertible `M`, or `None` if singular.
    fn solve_q(mut m: Vec<Vec<u64>>, mut b: Vec<u64>) -> Option<Vec<u64>> {
        let n = b.len();
        for col in 0..n {
            let piv = (col..n).find(|&r| m[r][col] != 0)?;
            m.swap(col, piv);
            b.swap(col, piv);
            let inv = mod_inv(m[col][col], Q_STREAM);
            for v in m[col].iter_mut() {
                *v = mul_q(*v, inv);
            }
            b[col] = mul_q(b[col], inv);
            for r in 0..n {
                if r != col && m[r][col] != 0 {
                    let f = m[r][col];
                    for k in 0..n {
                        m[r][k] = sub_q(m[r][k], mul_q(f, m[col][k]));
                    }
                    b[r] = sub_q(b[r], mul_q(f, b[col]));
                }
            }
        }
        Some(b)
    }

    /// The pad budget is exact. Receipts `(round, leaf)` open `P + reply_mask` on one leaf of 64
    /// coordinates, each on a different `e`-scalar pad block. With `e` receipts (across rounds,
    /// leaves and requests) every transcript is explained by any other plaintext under some pads,
    /// so it says nothing about `P`. One more receipt on the same blocks hands out a fixed linear
    /// combination of plaintexts, which is why the client stops emitting receipts at `pad_e`. A
    /// liar corrupting every leaf of a reply is convicted once per round, so it spends one unit.
    #[test]
    fn pad_budget_hides_e_receipts_across_rounds_and_e_plus_one_leaks() {
        let e = 3;
        let mut next = seeded_words(b"pad-budget");
        let pads: Vec<u64> = (0..MERKLE_LEAF * e).map(|_| uniform_q(&mut next)).collect();
        let nonce = [9u8; 32];
        let count = 4 * MERKLE_LEAF;
        // (round, request digest, opened leaf): two leaves of one round, then later rounds.
        let receipts: Vec<(u32, [u8; 32], usize)> =
            vec![(5, [1; 32], 0), (5, [1; 32], 3), (9, [2; 32], 1), (12, [3; 32], 2)];
        let plain: Vec<Vec<u64>> = receipts.iter().map(|_| (0..count).map(|_| uniform_q(&mut next)).collect()).collect();
        let opened: Vec<Vec<u64>> = receipts
            .iter()
            .zip(&plain)
            .map(|(&(r, d, leaf), p)| {
                let m = reply_mask(&nonce, r, &d, &pads, count);
                (leaf * MERKLE_LEAF..(leaf + 1) * MERKLE_LEAF).map(|c| add_q(p[c], m[c])).collect()
            })
            .collect();
        let h_of = |j: usize, off: usize| {
            let (r, d, leaf) = receipts[j];
            mask_coefficients(&nonce, r, &d, e, leaf * MERKLE_LEAF + off)
        };

        // e receipts: for an unrelated plaintext guess, solve every block's pads and re-derive the
        // exact transcript.
        let guess: Vec<Vec<u64>> = (0..e).map(|_| (0..count).map(|_| uniform_q(&mut next)).collect()).collect();
        let mut alt = vec![0u64; MERKLE_LEAF * e];
        for off in 0..MERKLE_LEAF {
            let hm: Vec<Vec<u64>> = (0..e).map(|j| h_of(j, off)).collect();
            let rhs: Vec<u64> =
                (0..e).map(|j| sub_q(opened[j][off], guess[j][receipts[j].2 * MERKLE_LEAF + off])).collect();
            let w = solve_q(hm, rhs).expect("e independent mask rows");
            alt[off * e..(off + 1) * e].copy_from_slice(&w);
        }
        assert_ne!(alt, pads);
        for j in 0..e {
            let (r, d, leaf) = receipts[j];
            let m = reply_mask(&nonce, r, &d, &alt, count);
            for off in 0..MERKLE_LEAF {
                let c = leaf * MERKLE_LEAF + off;
                assert_eq!(add_q(guess[j][c], m[c]), opened[j][off], "receipt {j} coefficient {c}");
            }
        }

        // e + 1 receipts: lambda with sum_j lambda_j h_j = 0 cancels the pads on every block.
        for off in [0usize, 17, 63] {
            let ht: Vec<Vec<u64>> = (0..e).map(|k| (0..e).map(|j| h_of(j, off)[k]).collect()).collect();
            let last = h_of(e, off);
            let mu = solve_q(ht, last.iter().map(|&v| sub_q(0, v)).collect()).unwrap();
            let lam: Vec<u64> = mu.into_iter().chain([1]).collect();
            let comb = |vals: &dyn Fn(usize) -> u64| (0..=e).fold(0u64, |a, j| add_q(a, mul_q(lam[j], vals(j))));
            let from_receipts = comb(&|j| opened[j][off]);
            let from_plain = comb(&|j| plain[j][receipts[j].2 * MERKLE_LEAF + off]);
            assert_eq!(from_receipts, from_plain, "e + 1 receipts reveal a plaintext combination at offset {off}");
        }

        // One liar on every coordinate of a reply: one conviction, one unit of budget.
        let cfg = QuorumConfig::new(2, 7, 2).unwrap();
        let s: Vec<u64> = (0..count).map(|_| uniform_q(&mut next)).collect();
        let ys = replies(&cfg, &s, &[(4, (0..count).collect())]);
        let d = decode(&cfg, &ys, &[0, 1, 2, 3, 4, 5, 6]).unwrap();
        assert_eq!(d.value, s);
        assert_eq!(d.convictions, vec![Conviction { responder: 4, coordinate: 0 }]);
    }

    #[test]
    fn malformed_shares_are_refused() {
        assert_eq!(lift_ternary(&vec![2i8; RING_N]), Err(QuorumError::BadShare));
        assert!(shard_unmask(&poly(1), &poly(2), &vec![Q_STREAM; RING_N]).is_err());
        let cfg = QuorumConfig::new(1, 4, 1).unwrap();
        assert_eq!(shamir_split(&[Q_STREAM], &cfg, &mut seeded_words(b"x")), Err(QuorumError::BadShare));
    }

    #[test]
    fn shamir_shares_span_the_full_58_bit_field_and_unmask_linearly() {
        assert_eq!(stream_q_bits(), 58);
        let cfg = QuorumConfig::new(2, 7, 2).unwrap();
        let s = lift_ternary(&ternary(7)).unwrap();
        let shares = shamir_split(&s, &cfg, &mut seeded_words(b"uniform-58bit-q-stream")).unwrap();
        let above_57 = shares.iter().flatten().filter(|&&c| c >= 1 << 57).count();
        assert!(above_57 > 6000, "about half of 7 * 2048 coefficients exceed 2^57: {above_57}");
        let (a1, a2) = (poly(1), poly(2));
        let parts: Vec<Vec<u64>> = shares.iter().map(|sh| shard_unmask(&a1, &a2, sh).unwrap()).collect();
        let xs: Vec<u64> = (2..5).map(alpha).collect();
        let ys: Vec<&[u64]> = (2..5).map(|i| parts[i].as_slice()).collect();
        assert_eq!(interpolate_at_zero(&xs, &ys), shard_unmask(&a1, &a2, &s).unwrap());
    }

    #[test]
    fn reduce_u128_q_matches_exact_division_at_extremes() {
        let mut next = seeded_words(b"reduce-u128");
        let edges = [
            0u128,
            1,
            Q_STREAM as u128 - 1,
            Q_STREAM as u128,
            Q_STREAM as u128 + 1,
            (1u128 << 58) - 1,
            1u128 << 58,
            (Q_STREAM as u128) * (Q_STREAM as u128),
            u64::MAX as u128,
            u128::MAX - 1,
            u128::MAX,
        ];
        for v in edges {
            assert_eq!(reduce_u128_q(v), (v % Q_STREAM as u128) as u64);
        }
        for _ in 0..4096 {
            let v = ((next() as u128) << 64) | (next() as u128);
            assert_eq!(reduce_u128_q(v), (v % Q_STREAM as u128) as u64);
        }
    }

    #[test]
    fn validate_rejects_overflow_and_blame_blocks_single_silicon_witness_stuffing() {
        let bad_cfg = QuorumConfig {
            threshold_t: usize::MAX / 2,
            total_n: 10,
            max_byzantine_e: usize::MAX / 2,
            max_per_vendor: 1,
            max_per_silicon: 1,
        };
        assert!(matches!(bad_cfg.validate(), Err(QuorumError::BadConfig(_))));

        let y0 = vec![1u64; 4];
        assert_eq!(
            decode_robust(&[1, 1, 2, 3], &[&y0, &y0, &y0, &y0], 1, 1, &mut seeded_words(b"d")),
            Err(QuorumError::BadShare)
        );
        assert_eq!(
            decode_robust(&[1, 2, 3, Q_STREAM], &[&y0, &y0, &y0, &y0], 1, 1, &mut seeded_words(b"d")),
            Err(QuorumError::BadShare)
        );
        let bad_y = vec![Q_STREAM; 4];
        assert_eq!(
            decode_robust(&[1, 2, 3, 4], &[&y0, &y0, &y0, &bad_y], 1, 1, &mut seeded_words(b"d")),
            Err(QuorumError::BadShare)
        );

        let r = Rig::new();
        let cfg = QuorumConfig::new(2, 6, 1).unwrap();
        assert!(cfg.silicon_break_safe());
        let (anchors, allow, at) = (r.anchors(), BTreeSet::from([r.binary]), VerifyTime::at(test_rig::NOW));
        let n = cfg.total_n;
        let s = poly(9);
        let shares = shamir_split(&s, &cfg, &mut seeded_words(b"stuff")).unwrap();
        let mut sh = Vec::new();
        let mut next = seeded_words(b"stuff-keys");
        for i in 0..n {
            let v = if i == 0 { TeeVendor::AmdSevSnp } else { TeeVendor::AwsNitro };
            let mut seed = [0u8; 57];
            for ch in seed.chunks_mut(8) {
                ch.copy_from_slice(&next().to_le_bytes()[..ch.len()]);
            }
            let key = Ed448SigningKey::from_seed(seed);
            let shard_nonce = [0xB0u8.wrapping_add(i as u8); 32];
            let (signer, session_nonce) =
                attested(&r, v, &key, i as u8, [i as u8 + 10; 56], [i as u8 + 80; 32], shard_nonce);
            sh.push(Shard { signer, key, alpha: alpha(i), shard_nonce, session_nonce });
        }
        let roots: Vec<(u64, [u8; 32], [u8; 32])> = (0..n)
            .map(|i| (alpha(i), payload_root(&shares[i]), sh[i].shard_nonce))
            .collect();
        let cfg_digest = deal_config_digest(cfg.max_byzantine_e, b"hdr");
        let cbody = certify_body(55, RING_N as u64, &cfg_digest, &roots);
        let dealing_nonce = derive_dealing_nonce(&r.nonce, &cbody);
        let certs: Vec<([u64; 2], Ed448Signature)> = (0..n)
            .map(|i| {
                let v = certify_values(&dealing_nonce, &cbody, &shares[i]);
                (v, sign(&sh[i], 3, OP_CERTIFY, &cbody, &v).1)
            })
            .collect();
        let body = [55u32.to_le_bytes().as_slice(), &[7; 32]].concat();
        let mut out = shares.clone();
        for i in 1..n {
            out[i][10] = add_q(out[i][10], 42);
        }
        let signed: Vec<([u8; 32], Ed448Signature)> = (0..n).map(|i| sign(&sh[i], 4, 5, &body, &out[i])).collect();
        let pt = |i: usize| {
            BlamePoint::new(
                sh[i].signer.clone(),
                sh[i].alpha,
                sh[i].shard_nonce,
                certs[i].0,
                certs[i].1,
                &out[i],
                signed[i].0,
                signed[i].1,
                10,
            )
        };
        let forged = ShardBlameReceipt {
            session_nonce: r.nonce,
            threshold_t: cfg.threshold_t,
            max_byzantine_e: cfg.max_byzantine_e,
            certify_round: 3,
            certify_body: cbody,
            round: 4,
            op: 5,
            request_body: body,
            count: RING_N as u64,
            coordinate: 10,
            accused: pt(0),
            witnesses: (1..=cfg.min_replies()).map(pt).collect(),
        };
        assert_eq!(
            forged.verify(&cfg, &anchors, &allow, at),
            Err(BlameError::Attestation(QuorumError::SiliconOverCap {
                vendor: TeeVendor::AwsNitro,
                have: 3,
                cap: 2,
            }))
        );
    }
}
