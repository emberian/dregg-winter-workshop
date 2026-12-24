// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rival-silicon attestation triad: AMD SEV-SNP, Intel TDX DCAP v4, and AWS Nitro Enclaves
//! evidence verified through [`tee_verify_core`] and reduced to a [`QuoteEnvelope`]
//! `(vendor, measurement_sha384, shard_pubkey, nonce)`.
//!
//! [`TriadPolicy::verify_triad`] demands exactly one enclave from each of the three vendors
//! (`distinct_vendors == 3`), each chaining to a pinned vendor X.509 root, launched from approved
//! software ([`tee_verify_core::VerifiedAttestation::measurement`] says what that covers for each vendor), all bound to one session nonce, with distinct ephemeral shard keys.
//! [`TriadSeed::provision`] then turns an accepted triad into the condenser seed, built from one
//! contribution per enclave.

use std::collections::{BTreeMap, BTreeSet};

use dragons_breath_core::field::{fadd, Mat, Xof};
use sha2::{Digest, Sha384, Sha512};
use aes::cipher::zeroize::Zeroize;

pub use tee_verify_core::{
    fold_tdx_measurement, Evidence, TcbStatus, TeeVendor as Vendor, TrustAnchors, VerifyError, VerifyPolicy, VerifyTime,
};

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TriadError {
    Parse(String),
    BadSignature(Vendor),
    UnpinnedRoot(Vendor),
    UnpinnedMeasurement(Vendor),
    ReportDataMismatch(Vendor),
    DuplicateShardKey,
    VendorCount { have: usize, need: usize },
    EnclaveCount { have: usize, min: usize, max: Option<usize> },
    VendorConcentration { vendor: Vendor, have: usize, max: usize },
    InvalidQuorumSpec(&'static str),
    ShareCountMismatch { have: usize, want: usize },
    ThresholdNotMet { have: usize, need: usize },
    DuplicateShareIndex(u8),
    ReplayedNonce,
    Policy { vendor: Vendor, detail: String },
    TcbBelowPolicy(Vendor),
    Revoked(Vendor),
}

impl std::fmt::Display for TriadError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "{self:?}")
    }
}
impl std::error::Error for TriadError {}

/// A vendor-neutral, verified quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuoteEnvelope {
    pub vendor: Vendor,
    pub measurement_sha384: [u8; 48],
    pub shard_pubkey: [u8; 32],
    pub nonce: [u8; 32],
}

/// The 64 bytes every vendor's user-data / report-data slot must carry: a SHA-512 binding of the
/// session nonce and the enclave's ephemeral shard key.
pub fn report_data_binding(nonce: &[u8; 32], shard_pubkey: &[u8; 32]) -> [u8; 64] {
    let mut h = Sha512::new();
    h.update(b"DRAGONSBREATH/TRIAD/REPORTDATA/v1");
    h.update(nonce);
    h.update(shard_pubkey);
    h.finalize().into()
}

pub fn sha384(bytes: &[u8]) -> [u8; 48] {
    Sha384::digest(bytes).into()
}

/// One enclave's offer: vendor-native evidence plus the ephemeral shard key it claims.
#[derive(Clone, Debug)]
pub struct EnclaveOffer {
    pub evidence: Evidence,
    pub shard_pubkey: [u8; 32],
}

/// Generalized `(t, N)` / `(k, M)` vendor-diverse attestation quorum specification.
///
/// Replaces hardcoded 3-of-3 triad assumptions with an explicit quorum policy:
/// - `min_enclaves` / `max_enclaves`: bounds on total attested enclaves `N` (distinct shard keys).
/// - `min_vendors`: minimum number of distinct hardware TEE vendors (`1 <= min_vendors <= min_enclaves`).
/// - `max_per_vendor`: optional per-vendor concentration ceiling (setting `Some(threshold - 1)`
///   ensures no single compromised vendor can reconstruct a `(threshold, N)` seed).
/// - `threshold`: reconstruction threshold `t` (`1 <= t <= min_enclaves`; `t == N` is full `N`-of-`N`
///   additive/XOR sharing, while `t < N` enables `(t, N)` Shamir threshold recovery over `GF(256)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuorumSpec {
    pub min_enclaves: usize,
    pub max_enclaves: Option<usize>,
    pub min_vendors: usize,
    pub max_per_vendor: Option<usize>,
    pub threshold: usize,
}

impl QuorumSpec {
    /// Strict 3-of-3 rival-silicon triad (1 AMD SEV-SNP + 1 Intel TDX + 1 AWS Nitro).
    pub const fn triad() -> Self {
        Self {
            min_enclaves: 3,
            max_enclaves: Some(3),
            min_vendors: 3,
            max_per_vendor: Some(1),
            threshold: 3,
        }
    }

    /// Construct a validated `(threshold, min_enclaves)` quorum requiring at least `min_vendors`
    /// distinct hardware TEE vendors.
    pub fn new(min_enclaves: usize, min_vendors: usize, threshold: usize) -> Result<Self, TriadError> {
        if min_enclaves == 0 || min_enclaves > 255 {
            return Err(TriadError::InvalidQuorumSpec("min_enclaves must be in 1..=255"));
        }
        if min_vendors == 0 || min_vendors > min_enclaves {
            return Err(TriadError::InvalidQuorumSpec("min_vendors must be in 1..=min_enclaves"));
        }
        if threshold == 0 || threshold > min_enclaves {
            return Err(TriadError::InvalidQuorumSpec("threshold must be in 1..=min_enclaves"));
        }
        Ok(Self {
            min_enclaves,
            max_enclaves: None,
            min_vendors,
            max_per_vendor: None,
            threshold,
        })
    }

    pub const fn with_max_enclaves(mut self, max_enclaves: usize) -> Self {
        self.max_enclaves = Some(max_enclaves);
        self
    }

    pub const fn with_max_per_vendor(mut self, max_per_vendor: usize) -> Self {
        self.max_per_vendor = Some(max_per_vendor);
        self
    }

    fn validate(&self) -> Result<(), TriadError> {
        if self.min_enclaves == 0 || self.min_enclaves > 255 {
            return Err(TriadError::InvalidQuorumSpec("min_enclaves must be in 1..=255"));
        }
        if let Some(mx) = self.max_enclaves {
            if mx < self.min_enclaves || mx > 255 {
                return Err(TriadError::InvalidQuorumSpec("max_enclaves must be in min_enclaves..=255"));
            }
        }
        if self.min_vendors == 0 || self.min_vendors > self.min_enclaves {
            return Err(TriadError::InvalidQuorumSpec("min_vendors must be in 1..=min_enclaves"));
        }
        if self.threshold == 0 || self.threshold > self.min_enclaves {
            return Err(TriadError::InvalidQuorumSpec("threshold must be in 1..=min_enclaves"));
        }
        if let Some(mpv) = self.max_per_vendor {
            if mpv == 0 {
                return Err(TriadError::InvalidQuorumSpec("max_per_vendor must be >= 1"));
            }
        }
        Ok(())
    }
}

/// What the client pins: hardware X.509 roots (plus optional CRLs and Intel DCAP collateral),
/// verification policy and timestamp, per-vendor governance-approved binary measurements, and the
/// session nonce.
#[derive(Clone, Debug)]
pub struct TriadPolicy {
    pub anchors: TrustAnchors,
    pub verify_policy: VerifyPolicy,
    pub time: VerifyTime,
    /// Approved values of [`tee_verify_core::VerifiedAttestation::measurement`] per vendor: for a TDX domain that is
    /// the fold of its firmware's, kernel's and disk's registers, and not `MRTD`.
    pub allowed_measurements: BTreeMap<Vendor, BTreeSet<[u8; 48]>>,
    pub session_nonce: [u8; 32],
}

impl TriadPolicy {
    /// Production policy anchored to embedded real vendor roots (AWS Nitro Root G1, AMD
    /// Milan/Genoa/Turin ARKs, Intel SGX Root CA) under the strict default [`VerifyPolicy`]: a
    /// TDX offer is refused until `anchors.tdx_collateral` carries Intel's DCAP collateral.
    pub fn production(
        session_nonce: [u8; 32],
        allowed_measurements: BTreeMap<Vendor, BTreeSet<[u8; 48]>>,
        time: VerifyTime,
    ) -> Self {
        Self {
            anchors: TrustAnchors::production(),
            verify_policy: VerifyPolicy::default(),
            time,
            allowed_measurements,
            session_nonce,
        }
    }

    /// Production policy with a signed Intel PCS/PCCS collateral bundle and any AMD KDS CRLs
    /// loaded from operator-supplied files. TDX uses the bundle's signed TCB info/QE identity and
    /// root/PCK CRLs; SNP verification remains fail-closed until both ARK- and ASK-issued CRLs are
    /// present for the product chain being verified.
    pub fn production_with_collateral(
        session_nonce: [u8; 32],
        allowed_measurements: BTreeMap<Vendor, BTreeSet<[u8; 48]>>,
        time: VerifyTime,
        tdx_collateral_json: &str,
        snp_crl_ders: &[Vec<u8>],
    ) -> Result<Self, String> {
        let mut anchors = TrustAnchors::production()
            .with_tdx_collateral_json(tdx_collateral_json)?;
        for crl in snp_crl_ders {
            anchors = anchors.with_amd_crl(crl.clone());
        }
        Ok(Self {
            anchors,
            verify_policy: VerifyPolicy::default(),
            time,
            allowed_measurements,
            session_nonce,
        })
    }

    /// Verify hardware evidence under this policy without applying the triad's per-session
    /// measurement and report-data gates. Client verifier tools use this to inspect collateral;
    /// [`TriadPolicy::verify_offer`] additionally enforces both of those admission gates.
    pub fn verify_attestation(
        &self,
        evidence: &Evidence,
    ) -> Result<tee_verify_core::VerifiedAttestation, TriadError> {
        let vendor = evidence.vendor();
        tee_verify_core::verify_evidence_with_policy(
            evidence,
            &self.anchors,
            self.time,
            &self.verify_policy,
        )
        .map_err(|e| map_verify_error(vendor, e))
    }

    pub fn verify_offer(&self, offer: &EnclaveOffer) -> Result<QuoteEnvelope, TriadError> {
        let vendor = offer.evidence.vendor();
        let att = self.verify_attestation(&offer.evidence)?;

        if att.measurement == [0u8; 48] {
            return Err(TriadError::UnpinnedMeasurement(vendor));
        }
        let ok = self
            .allowed_measurements
            .get(&vendor)
            .is_some_and(|s| s.contains(&att.measurement));
        if !ok {
            return Err(TriadError::UnpinnedMeasurement(vendor));
        }
        let expected_rd = report_data_binding(&self.session_nonce, &offer.shard_pubkey);
        if att.report_data.as_slice() != expected_rd.as_slice() {
            return Err(TriadError::ReportDataMismatch(vendor));
        }
        Ok(QuoteEnvelope {
            vendor,
            measurement_sha384: att.measurement,
            shard_pubkey: offer.shard_pubkey,
            nonce: self.session_nonce,
        })
    }

    /// Verify a generalized `(t, N)` / `(k, M)` vendor-diverse enclave quorum under `spec`.
    ///
    /// Verifies every offer's hardware signature, pinned root, governance measurement, and
    /// report-data binding; enforces distinct ephemeral `shard_pubkey`s, enclave count bounds,
    /// distinct vendor diversity (`>= spec.min_vendors`), and optional per-vendor concentration
    /// caps (`<= spec.max_per_vendor`). Returns envelopes deterministically ordered by
    /// `(vendor, shard_pubkey)`.
    pub fn verify_quorum(
        &self,
        offers: &[EnclaveOffer],
        spec: QuorumSpec,
    ) -> Result<Vec<QuoteEnvelope>, TriadError> {
        spec.validate()?;
        let mut envs = Vec::with_capacity(offers.len());
        let mut keys = BTreeSet::new();
        let mut per_vendor: BTreeMap<Vendor, usize> = BTreeMap::new();
        for o in offers {
            let e = self.verify_offer(o)?;
            if !keys.insert(e.shard_pubkey) {
                return Err(TriadError::DuplicateShardKey);
            }
            *per_vendor.entry(e.vendor).or_insert(0) += 1;
            envs.push(e);
        }
        if per_vendor.len() < spec.min_vendors {
            return Err(TriadError::VendorCount {
                have: per_vendor.len(),
                need: spec.min_vendors,
            });
        }
        if envs.len() < spec.min_enclaves || spec.max_enclaves.is_some_and(|mx| envs.len() > mx) {
            return Err(TriadError::EnclaveCount {
                have: envs.len(),
                min: spec.min_enclaves,
                max: spec.max_enclaves,
            });
        }
        if let Some(max_pv) = spec.max_per_vendor {
            for (&vendor, &count) in &per_vendor {
                if count > max_pv {
                    return Err(TriadError::VendorConcentration {
                        vendor,
                        have: count,
                        max: max_pv,
                    });
                }
            }
        }
        envs.sort_by(|a, b| (a.vendor, a.shard_pubkey).cmp(&(b.vendor, b.shard_pubkey)));
        Ok(envs)
    }

    /// Strict 3-of-3 rival-silicon triad special case (`QuorumSpec::triad()`): exactly three
    /// offers, one per vendor (`distinct_vendors == 3`), every one verified, shard keys distinct.
    pub fn verify_triad(&self, offers: &[EnclaveOffer]) -> Result<[QuoteEnvelope; 3], TriadError> {
        let envs = match self.verify_quorum(offers, QuorumSpec::triad()) {
            Ok(v) => v,
            Err(TriadError::EnclaveCount { .. }) | Err(TriadError::VendorConcentration { .. }) => {
                // Preserve exact TriadError::VendorCount reporting for legacy 3-of-3 callers.
                let vendors: BTreeSet<Vendor> = offers.iter().map(|o| o.evidence.vendor()).collect();
                return Err(TriadError::VendorCount {
                    have: vendors.len(),
                    need: 3,
                });
            }
            Err(e) => return Err(e),
        };
        Ok(envs.try_into().unwrap())
    }
}

fn map_verify_error(vendor: Vendor, err: VerifyError) -> TriadError {
    match err {
        VerifyError::NoPinnedRoot(_) | VerifyError::UnpinnedRoot => {
            TriadError::UnpinnedRoot(vendor)
        }
        VerifyError::Signature(_) => TriadError::BadSignature(vendor),
        VerifyError::TcbBelowPolicy(_) => TriadError::TcbBelowPolicy(vendor),
        VerifyError::Revoked(_) => TriadError::Revoked(vendor),
        VerifyError::MissingCrl { cert, .. } => TriadError::Policy {
            vendor,
            detail: format!("missing required CRL covering {cert}"),
        },
        VerifyError::Policy(detail) | VerifyError::Freshness(detail) => {
            TriadError::Policy { vendor, detail }
        }
        VerifyError::MissingCollateral => TriadError::Policy {
            vendor,
            detail: "missing required DCAP collateral".into(),
        },
        VerifyError::ReportData(_) => TriadError::ReportDataMismatch(vendor),
        VerifyError::Chain(msg) => {
            if msg.contains("signature") {
                TriadError::BadSignature(vendor)
            } else {
                TriadError::Parse(msg)
            }
        }
        VerifyError::Parse(msg) => TriadError::Parse(msg),
    }
}

/// Privacy of a `(threshold, N)` quorum seed holds iff the enclaves controlled by compromised
/// vendors in `broken` number strictly fewer than `threshold` (for `N`-of-`N` additive/XOR seeds
/// with `threshold == N`, privacy holds iff at least one enclave's vendor lies outside `broken`).
pub fn quorum_seed_private(
    envs: &[QuoteEnvelope],
    broken: &BTreeSet<Vendor>,
    threshold: usize,
) -> bool {
    if threshold == 0 || threshold > envs.len() {
        return false;
    }
    let compromised = envs.iter().filter(|e| broken.contains(&e.vendor)).count();
    compromised < threshold
}

/// Privacy of the session seed holds unless every enclave of an accepted triad is broken: some
/// enclave's vendor must lie outside `broken`.
pub fn seed_private(envs: &[QuoteEnvelope; 3], broken: &BTreeSet<Vendor>) -> bool {
    quorum_seed_private(envs, broken, 3)
}

// ---------------------------------------------------------------------------------------------
// Condenser seed provisioning
// ---------------------------------------------------------------------------------------------

/// Remembers which session nonces already produced a seed, so one attested triad cannot be
/// replayed into a second provisioning.
#[derive(Debug, Default)]
pub struct NonceLedger(BTreeSet<[u8; 32]>);

impl NonceLedger {
    pub fn new() -> Self {
        Self::default()
    }

    /// Marks `nonce` used; fails if it already was.
    pub fn consume(&mut self, nonce: &[u8; 32]) -> Result<(), TriadError> {
        if self.0.insert(*nonce) {
            Ok(())
        } else {
            Err(TriadError::ReplayedNonce)
        }
    }
}

// Minimal constant-time GF(2^8) helpers (poly 0x11d) for (t, N) Shamir threshold seed recovery.
fn gf256_mul(mut a: u8, mut b: u8) -> u8 {
    let mut p = 0u8;
    for _ in 0..8 {
        let mask = 0u8.wrapping_sub(b & 1);
        p ^= a & mask;
        let hi = ((a as i8) >> 7) as u8;
        a = (a << 1) ^ (hi & 0x1d);
        b >>= 1;
    }
    p
}

fn gf256_inv(a: u8) -> u8 {
    debug_assert_ne!(a, 0);
    // a^{254} in GF(2^8) via fixed addition chain (constant-time).
    let a2 = gf256_mul(a, a);
    let a3 = gf256_mul(a2, a);
    let a6 = gf256_mul(a3, a3);
    let a12 = gf256_mul(a6, a6);
    let a15 = gf256_mul(a12, a3);
    let a30 = gf256_mul(a15, a15);
    let a60 = gf256_mul(a30, a30);
    let a120 = gf256_mul(a60, a60);
    let a126 = gf256_mul(a120, a6);
    let a127 = gf256_mul(a126, a);
    gf256_mul(a127, a127)
}

/// Generalized `(t, N)` vendor-diverse condenser seed provisioned from `N` attested enclaves.
///
/// All secret share material is zeroized on `Drop`.
pub struct QuorumSeed {
    pub envelopes: Vec<QuoteEnvelope>,
    pub threshold: usize,
    shares: Vec<[u8; 32]>,
}

impl Drop for QuorumSeed {
    fn drop(&mut self) {
        for sh in &mut self.shares {
            sh.zeroize();
        }
    }
}

impl QuorumSeed {
    /// Verify `offers` under `(policy, spec)`, burn `policy.session_nonce` in `ledger`, and accept
    /// one 32-byte contribution per verified enclave (in the deterministic `(vendor, shard_pubkey)`
    /// order returned by [`TriadPolicy::verify_quorum`]).
    pub fn provision(
        policy: &TriadPolicy,
        ledger: &mut NonceLedger,
        spec: QuorumSpec,
        offers: &[EnclaveOffer],
        contributions: Vec<[u8; 32]>,
    ) -> Result<QuorumSeed, TriadError> {
        let envelopes = policy.verify_quorum(offers, spec)?;
        if contributions.len() != envelopes.len() {
            return Err(TriadError::ShareCountMismatch {
                have: contributions.len(),
                want: envelopes.len(),
            });
        }
        ledger.consume(&policy.session_nonce)?;
        Ok(QuorumSeed {
            envelopes,
            threshold: spec.threshold,
            shares: contributions,
        })
    }

    /// Combined 32-byte seed (`XOR_{i=0}^{N-1} c_i`).
    pub fn seed(&self) -> [u8; 32] {
        let mut s = [0u8; 32];
        for sh in &self.shares {
            for (a, b) in s.iter_mut().zip(sh) {
                *a ^= b;
            }
        }
        s
    }

    /// XOF keyed by the combined seed and `label`.
    pub fn xof(&self, label: &[&[u8]]) -> Xof {
        let mut seed = self.seed();
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/QUORUM/SEED/v1", &seed];
        parts.extend_from_slice(label);
        let x = Xof::new(&parts);
        seed.zeroize();
        x
    }

    fn share_xof(&self, e: usize, label: &[&[u8]]) -> Xof {
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/QUORUM/SHARE/v1", &self.shares[e]];
        parts.extend_from_slice(label);
        Xof::new(&parts)
    }

    /// Uniform `M31` matrix equal to the sum of `N` independent enclave-keyed XOF streams.
    pub fn joint_mat(&self, label: &[&[u8]], r: usize, c: usize) -> Mat {
        let mut m = Mat::zeros(r, c);
        for e in 0..self.shares.len() {
            m.add_assign(&Mat::rand(r, c, &mut self.share_xof(e, label)));
        }
        m
    }

    /// `n` uniform `M31` elements equal to the sum of `N` independent enclave-keyed XOF streams.
    pub fn joint_m31(&self, label: &[&[u8]], n: usize) -> Vec<u32> {
        let mut out = vec![0u32; n];
        for e in 0..self.shares.len() {
            let mut x = self.share_xof(e, label);
            for o in out.iter_mut() {
                *o = fadd(*o, x.m31());
            }
        }
        out
    }

    /// Split `self.seed()` into `N` Shamir `(threshold, N)` shares `[(x_i, share_i)]` (`x_i = i + 1`)
    /// over `GF(2^8)` using polynomial randomness derived from `(self.seed(), entropy)`.
    /// Any `threshold` shares reconstruct `self.seed()`; fewer than `threshold` shares reveal 0 bits.
    pub fn split_threshold_shares(&self, entropy: &[u8; 32]) -> Result<Vec<(u8, [u8; 32])>, TriadError> {
        let n = self.envelopes.len();
        let t = self.threshold;
        if n == 0 || n > 255 || t == 0 || t > n {
            return Err(TriadError::InvalidQuorumSpec("invalid (threshold, N) for Shamir split"));
        }
        let mut secret = self.seed();
        let mut xof = Xof::new(&[
            b"DRAGONSBREATH/QUORUM/SHAMIR/v1",
            &secret,
            entropy,
            &(t as u64).to_le_bytes(),
            &(n as u64).to_le_bytes(),
        ]);
        // Draw `t - 1` random 32-byte polynomial coefficients `a_1 .. a_{t-1}`.
        let mut coeffs = vec![[0u8; 32]; t - 1];
        for c in &mut coeffs {
            xof.bytes(c);
        }
        let mut out = Vec::with_capacity(n);
        for i in 0..n {
            let x = (i + 1) as u8;
            let mut y = [0u8; 32];
            for byte_idx in 0..32 {
                // Horner evaluation: ((a_{t-1} * x + a_{t-2}) * x + ... ) * x + secret[byte_idx]
                let mut acc = 0u8;
                for c in coeffs.iter().rev() {
                    acc = gf256_mul(acc, x) ^ c[byte_idx];
                }
                y[byte_idx] = gf256_mul(acc, x) ^ secret[byte_idx];
            }
            out.push((x, y));
        }
        secret.zeroize();
        for c in &mut coeffs {
            c.zeroize();
        }
        Ok(out)
    }

    /// Reconstruct the 32-byte seed from any `threshold` distinct Shamir shares `(x_i, y_i)` (`x_i != 0`)
    /// via Lagrange interpolation at `x = 0` over `GF(2^8)`.
    pub fn reconstruct_threshold_seed(
        shares: &[(u8, [u8; 32])],
        threshold: usize,
    ) -> Result<[u8; 32], TriadError> {
        if threshold == 0 || threshold > 255 {
            return Err(TriadError::InvalidQuorumSpec("threshold must be in 1..=255"));
        }
        if shares.len() < threshold {
            return Err(TriadError::ThresholdNotMet {
                have: shares.len(),
                need: threshold,
            });
        }
        let used = &shares[..threshold];
        let mut seen = BTreeSet::new();
        for &(x, _) in used {
            if x == 0 || !seen.insert(x) {
                return Err(TriadError::DuplicateShareIndex(x));
            }
        }
        // Compute Lagrange basis evaluations at 0: L_i(0) = prod_{j != i} x_j / (x_j ^ x_i).
        let mut secret = [0u8; 32];
        for (i, &(xi, ref yi)) in used.iter().enumerate() {
            let mut num = 1u8;
            let mut den = 1u8;
            for (j, &(xj, _)) in used.iter().enumerate() {
                if i != j {
                    num = gf256_mul(num, xj);
                    den = gf256_mul(den, xj ^ xi);
                }
            }
            let lam = gf256_mul(num, gf256_inv(den));
            for byte_idx in 0..32 {
                secret[byte_idx] ^= gf256_mul(lam, yi[byte_idx]);
            }
        }
        Ok(secret)
    }
}

/// The condenser seed, held as three per-enclave contributions in vendor order (SNP, TDX, Nitro).
/// Zeroized on `Drop`.
pub struct TriadSeed {
    pub envelopes: [QuoteEnvelope; 3],
    shares: [[u8; 32]; 3],
}

impl Drop for TriadSeed {
    fn drop(&mut self) {
        for sh in &mut self.shares {
            sh.zeroize();
        }
    }
}

impl TriadSeed {
    /// Verifies the 3-of-3 triad under `policy`, burns the session nonce in `ledger`, and only
    /// then accepts the contributions (`contributions[i]` belongs to the enclave of vendor order
    /// `i`).
    pub fn provision(
        policy: &TriadPolicy,
        ledger: &mut NonceLedger,
        offers: &[EnclaveOffer],
        contributions: [[u8; 32]; 3],
    ) -> Result<TriadSeed, TriadError> {
        let envelopes = policy.verify_triad(offers)?;
        ledger.consume(&policy.session_nonce)?;
        Ok(TriadSeed {
            envelopes,
            shares: contributions,
        })
    }

    /// `c_0 xor c_1 xor c_2`.
    pub fn seed(&self) -> [u8; 32] {
        let mut s = [0u8; 32];
        for sh in &self.shares {
            for (a, b) in s.iter_mut().zip(sh) {
                *a ^= b;
            }
        }
        s
    }

    /// XOF keyed by the combined seed and `label`.
    pub fn xof(&self, label: &[&[u8]]) -> Xof {
        let seed = self.seed();
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/TRIAD/SEED/v1", &seed];
        parts.extend_from_slice(label);
        Xof::new(&parts)
    }

    fn share_xof(&self, e: usize, label: &[&[u8]]) -> Xof {
        let mut parts: Vec<&[u8]> = vec![b"DRAGONSBREATH/TRIAD/SHARE/v1", &self.shares[e]];
        parts.extend_from_slice(label);
        Xof::new(&parts)
    }

    /// Uniform `M31` matrix that is the sum of one stream per enclave.
    pub fn joint_mat(&self, label: &[&[u8]], r: usize, c: usize) -> Mat {
        let mut m = Mat::zeros(r, c);
        for e in 0..3 {
            m.add_assign(&Mat::rand(r, c, &mut self.share_xof(e, label)));
        }
        m
    }

    /// `n` uniform `M31` elements, the sum of one stream per enclave.
    pub fn joint_m31(&self, label: &[&[u8]], n: usize) -> Vec<u32> {
        let mut out = vec![0u32; n];
        for e in 0..3 {
            let mut x = self.share_xof(e, label);
            for o in out.iter_mut() {
                *o = fadd(*o, x.m31());
            }
        }
        out
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use tee_verify_core::synthetic::{self, Pki};

    const BINS: [&[u8]; 3] = [
        b"snp-condenser-v1",
        b"tdx-condenser-v1",
        b"nitro-condenser-v1",
    ];
    const NONCE: [u8; 32] = [7u8; 32];
    const NOW: i64 = 1_800_000_000;

    /// Ephemeral test-only PKI rig generated fresh from OS entropy (zero hardcoded keys).
    struct TestRig {
        snp: Pki,
        tdx: Pki,
        nitro: Pki,
    }

    impl TestRig {
        fn new() -> Self {
            Self {
                snp: synthetic::vendor_pki(Vendor::AmdSevSnp, "triad-snp"),
                tdx: synthetic::vendor_pki(Vendor::IntelTdx, "triad-tdx"),
                nitro: synthetic::vendor_pki(Vendor::AwsNitro, "triad-nitro"),
            }
        }

        fn anchors(&self) -> TrustAnchors {
            TrustAnchors {
                amd_ark: vec![self.snp.root.clone()],
                intel_root: vec![self.tdx.root.clone()],
                aws_nitro: vec![self.nitro.root.clone()],
                ..Default::default()
            }
        }

        fn policy(&self, nonce: [u8; 32], bins: [&[u8]; 3]) -> TriadPolicy {
            let mut allowed = BTreeMap::new();
            allowed.insert(Vendor::AmdSevSnp, BTreeSet::from([sha384(bins[0])]));
            allowed.insert(Vendor::IntelTdx, BTreeSet::from([synthetic::measured(Vendor::IntelTdx, sha384(bins[1]))]));
            allowed.insert(Vendor::AwsNitro, BTreeSet::from([sha384(bins[2])]));
            TriadPolicy {
                anchors: self.anchors(),
                verify_policy: VerifyPolicy::chain_only_offline(),
                time: VerifyTime::at(NOW),
                allowed_measurements: allowed,
                session_nonce: nonce,
            }
        }

        fn snp(&self, binary: &[u8], rd: [u8; 64]) -> Evidence {
            synthetic::evidence(Vendor::AmdSevSnp, &self.snp, sha384(binary), rd, NOW).unwrap()
        }

        fn tdx(&self, binary: &[u8], rd: [u8; 64]) -> Evidence {
            synthetic::evidence(Vendor::IntelTdx, &self.tdx, sha384(binary), rd, NOW).unwrap()
        }

        fn nitro(&self, binary: &[u8], rd: [u8; 64]) -> Evidence {
            synthetic::evidence(Vendor::AwsNitro, &self.nitro, sha384(binary), rd, NOW).unwrap()
        }

        fn offers(&self, nonce: [u8; 32], bins: [&[u8]; 3]) -> Vec<EnclaveOffer> {
            let keys = [[0xA1u8; 32], [0xB2u8; 32], [0xC3u8; 32]];
            vec![
                EnclaveOffer {
                    evidence: self.snp(bins[0], report_data_binding(&nonce, &keys[0])),
                    shard_pubkey: keys[0],
                },
                EnclaveOffer {
                    evidence: self.tdx(bins[1], report_data_binding(&nonce, &keys[1])),
                    shard_pubkey: keys[1],
                },
                EnclaveOffer {
                    evidence: self.nitro(bins[2], report_data_binding(&nonce, &keys[2])),
                    shard_pubkey: keys[2],
                },
            ]
        }
    }

    #[test]
    fn honest_triad_verifies_via_tee_verify_core() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let envs = pol.verify_triad(&rig.offers(NONCE, BINS)).unwrap();
        assert_eq!(
            envs.clone().map(|e| e.vendor),
            [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]
        );
        assert!(envs.iter().all(|e| e.nonce == NONCE));
        assert_eq!(envs[0].measurement_sha384, sha384(BINS[0]));
    }

    #[test]
    fn real_aws_nitro_attestation_document_accepted_by_production_anchors() {
        // Real Nitro document captured from a live AWS Nitro Enclave (`user_data = [0xAB; 32]`).
        // Previously `tee_triad.rs` rejected genuine AWS Nitro documents because it invented a
        // non-X.509 `cabundle` link format.
        let real_nitro = include_bytes!("../../../../tee-verify/crates/tee-verify-core/tests/data/nitro_att.bin");
        let rep = tee_verify_core::verify_nitro_core(real_nitro)
            .expect("real AWS Nitro document verifies against embedded AWS Nitro Root G1");
        assert_eq!(rep.user_data.as_deref(), Some(&[0xABu8; 32][..]));
        assert_eq!(rep.tcb, TcbStatus::NoPolicyOnPlatform);
    }

    #[test]
    fn real_intel_dcap_collateral_loading_rejects_stale_and_mismatched_bundles() {
        const NOW_OK: i64 = 1_751_328_000; // 2025-07-01, inside the valid bundle's windows
        const NOW_OLD: i64 = 1_772_323_200; // 2026-03-01, inside the mismatched bundle's windows
        let quote = include_bytes!(
            "../../../../tee-verify/crates/tee-verify-core/tests/data/tdx_quote"
        );
        let collateral = include_str!(
            "../../../../tee-verify/crates/tee-verify-core/tests/data/tdx_quote_collateral.json"
        );
        let mismatched_collateral = include_str!(
            "../../../../tee-verify/crates/tee-verify-core/tests/data/tdx_quote_outdated_collateral.json"
        );
        let mr_td: [u8; 48] = quote[48 + 136..48 + 136 + 48].try_into().unwrap();
        let reg = |at: usize| -> [u8; 48] { quote[48 + at..48 + at + 48].try_into().unwrap() };
        let booted = tee_verify_core::fold_tdx_measurement(&mr_td, &reg(328), &reg(376), &reg(424));
        let allowed = BTreeMap::from([(Vendor::IntelTdx, BTreeSet::from([booted]))]);
        let policy = TriadPolicy::production_with_collateral(
            NONCE,
            allowed.clone(),
            VerifyTime::at(NOW_OK),
            collateral,
            &[],
        )
        .expect("signed Intel collateral JSON loads");
        let att = policy
            .verify_attestation(&Evidence::Tdx(quote.to_vec()))
            .expect("real TDX hardware quote verifies with its signed collateral");
        assert_eq!(att.measurement, booted);
        assert_eq!(att.tcb, TcbStatus::MetPolicy);

        // Attestation succeeds, but an old captured quote cannot bypass the triad's fresh
        // session nonce/shard-key binding simply because its DCAP collateral is valid.
        assert_eq!(
            policy.verify_offer(&EnclaveOffer {
                evidence: Evidence::Tdx(quote.to_vec()),
                shard_pubkey: [0xA1; 32],
            }),
            Err(TriadError::ReportDataMismatch(Vendor::IntelTdx))
        );

        let mut stale = policy;
        stale.time = VerifyTime::at(NOW_OK + 31 * 24 * 60 * 60);
        assert!(
            stale.verify_attestation(&Evidence::Tdx(quote.to_vec())).is_err(),
            "TCB info / QE identity / CRLs past nextUpdate must be refused"
        );

        let mismatched = TriadPolicy::production_with_collateral(
            NONCE,
            allowed,
            VerifyTime::at(NOW_OLD),
            mismatched_collateral,
            &[],
        )
        .expect("the other real signed bundle parses");
        assert!(
            mismatched
                .verify_attestation(&Evidence::Tdx(quote.to_vec()))
                .is_err(),
            "collateral for a different platform/quote must not be substituted"
        );
        assert!(TriadPolicy::production_with_collateral(
            NONCE,
            BTreeMap::new(),
            VerifyTime::at(NOW_OK),
            "{}",
            &[],
        )
        .is_err());
    }

    /// Whoever runs the host may boot the approved firmware with a kernel of their own: such a quote is genuine and has the session's nonce.
    #[test]
    fn a_tdx_domain_with_another_kernel_under_the_approved_firmware_is_refused() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let key = [0xB2u8; 32];
        let offer = |kernel: u8| {
            // RTMR1 is at 376 in a TD report's body.
            let q = synthetic::tdx_quote_with(&rig.tdx, sha384(BINS[1]), report_data_binding(&NONCE, &key), |b| b[376] = kernel);
            EnclaveOffer { evidence: Evidence::Tdx(q), shard_pubkey: key }
        };
        assert!(pol.verify_offer(&offer(0)).is_ok());
        assert_eq!(pol.verify_offer(&offer(1)), Err(TriadError::UnpinnedMeasurement(Vendor::IntelTdx)));
    }

    #[test]
    fn two_vendors_is_not_a_triad() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let mut offers = rig.offers(NONCE, BINS);
        offers.truncate(2);
        assert_eq!(
            pol.verify_triad(&offers),
            Err(TriadError::VendorCount { have: 2, need: 3 })
        );
        let mut offers = rig.offers(NONCE, BINS);
        let k = [0x55u8; 32];
        offers[2] = EnclaveOffer {
            evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &k)),
            shard_pubkey: k,
        };
        assert_eq!(
            pol.verify_triad(&offers),
            Err(TriadError::VendorCount { have: 2, need: 3 })
        );
        let mut offers = rig.offers(NONCE, BINS);
        let k = [0x66u8; 32];
        offers.push(EnclaveOffer {
            evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &k)),
            shard_pubkey: k,
        });
        assert!(matches!(
            pol.verify_triad(&offers),
            Err(TriadError::VendorCount { need: 3, .. })
        ));
    }

    #[test]
    fn wrong_measurement_is_rejected_per_vendor() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let rd = report_data_binding(&NONCE, &k);
        for (ev, v) in [
            (rig.snp(b"evil", rd), Vendor::AmdSevSnp),
            (rig.tdx(b"evil", rd), Vendor::IntelTdx),
            (rig.nitro(b"evil", rd), Vendor::AwsNitro),
        ] {
            assert_eq!(
                pol.verify_offer(&EnclaveOffer {
                    evidence: ev,
                    shard_pubkey: k
                }),
                Err(TriadError::UnpinnedMeasurement(v))
            );
        }
        let off = EnclaveOffer {
            evidence: rig.snp(BINS[1], rd),
            shard_pubkey: k,
        };
        assert_eq!(
            pol.verify_offer(&off),
            Err(TriadError::UnpinnedMeasurement(Vendor::AmdSevSnp))
        );
    }

    #[test]
    fn foreign_pki_root_is_rejected_as_unpinned_root() {
        let rig = TestRig::new();
        let rogue = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let rd = report_data_binding(&NONCE, &k);

        for (ev, v) in [
            (rogue.snp(BINS[0], rd), Vendor::AmdSevSnp),
            (rogue.tdx(BINS[1], rd), Vendor::IntelTdx),
            (rogue.nitro(BINS[2], rd), Vendor::AwsNitro),
        ] {
            assert_eq!(
                pol.verify_offer(&EnclaveOffer {
                    evidence: ev,
                    shard_pubkey: k
                }),
                Err(TriadError::UnpinnedRoot(v))
            );
        }

        // Production roots reject synthetic PKIs. The production policy is the strict one, so
        // a TDX offer is refused for its missing DCAP collateral before its chain is looked at;
        // with that requirement dropped, it is refused for its root like the others.
        let prod = TriadPolicy::production(NONCE, pol.allowed_measurements.clone(), VerifyTime::at(NOW));
        let prod_offline = TriadPolicy {
            verify_policy: VerifyPolicy::chain_only_offline(),
            ..prod.clone()
        };
        for off in rig.offers(NONCE, BINS) {
            let vendor = off.evidence.vendor();
            let strict = if vendor == Vendor::IntelTdx {
                TriadError::Policy {
                    vendor,
                    detail: "missing required DCAP collateral".into(),
                }
            } else {
                TriadError::UnpinnedRoot(vendor)
            };
            assert_eq!(prod.verify_offer(&off), Err(strict));
            assert_eq!(prod_offline.verify_offer(&off), Err(TriadError::UnpinnedRoot(vendor)));
        }
    }

    #[test]
    fn tampered_and_truncated_evidence_is_rejected() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        for off in rig.offers(NONCE, BINS) {
            // Flip critical bytes in each vendor's report/quote.
            let mut tampered = off.clone();
            match &mut tampered.evidence {
                Evidence::SevSnp { report, .. } => report[0x90] ^= 1,
                Evidence::Tdx(b) => b[48 + 136] ^= 1,
                Evidence::Nitro(b) => {
                    let n = b.len();
                    b[n - 5] ^= 1;
                }
            }
            assert!(
                matches!(pol.verify_offer(&tampered), Err(TriadError::BadSignature(_))),
                "tamper must fail signature for {:?}",
                off.evidence.vendor()
            );

            // Truncated evidence rejected.
            let mut truncated = off.clone();
            match &mut truncated.evidence {
                Evidence::SevSnp { report, .. } => report.truncate(report.len() / 2),
                Evidence::Tdx(b) | Evidence::Nitro(b) => b.truncate(b.len() / 2),
            }
            assert!(
                matches!(pol.verify_offer(&truncated), Err(TriadError::Parse(_))),
                "truncation must fail parse for {:?}",
                off.evidence.vendor()
            );

            // Non-zero trailing garbage rejected.
            let mut trailing = off.clone();
            match &mut trailing.evidence {
                Evidence::SevSnp { report, .. } => report.push(0xAA),
                Evidence::Tdx(b) | Evidence::Nitro(b) => b.push(0xAA),
            }
            assert!(pol.verify_offer(&trailing).is_err());
        }
    }

    #[test]
    fn stale_nonce_and_swapped_shard_key_are_rejected() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [1u8; 32];
        let old = report_data_binding(&[9u8; 32], &k);
        for ev in [rig.snp(BINS[0], old), rig.tdx(BINS[1], old), rig.nitro(BINS[2], old)] {
            let v = ev.vendor();
            assert_eq!(
                pol.verify_offer(&EnclaveOffer {
                    evidence: ev,
                    shard_pubkey: k
                }),
                Err(TriadError::ReportDataMismatch(v))
            );
        }
        let rd = report_data_binding(&NONCE, &k);
        assert_eq!(
            pol.verify_offer(&EnclaveOffer {
                evidence: rig.snp(BINS[0], rd),
                shard_pubkey: [2u8; 32]
            }),
            Err(TriadError::ReportDataMismatch(Vendor::AmdSevSnp))
        );
        let recorded = rig.offers(NONCE, BINS);
        let next = rig.policy([8u8; 32], BINS);
        assert!(next.verify_triad(&recorded).is_err());
    }

    #[test]
    fn duplicate_shard_keys_rejected() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let k = [4u8; 32];
        let rd = report_data_binding(&NONCE, &k);
        let offers = vec![
            EnclaveOffer {
                evidence: rig.snp(BINS[0], rd),
                shard_pubkey: k,
            },
            EnclaveOffer {
                evidence: rig.tdx(BINS[1], rd),
                shard_pubkey: k,
            },
            EnclaveOffer {
                evidence: rig.nitro(BINS[2], rd),
                shard_pubkey: k,
            },
        ];
        assert_eq!(pol.verify_triad(&offers), Err(TriadError::DuplicateShardKey));
    }

    #[test]
    fn seed_privacy_needs_one_unbroken_vendor() {
        let rig = TestRig::new();
        let envs = rig
            .policy(NONCE, BINS)
            .verify_triad(&rig.offers(NONCE, BINS))
            .unwrap();
        let two = BTreeSet::from([Vendor::AmdSevSnp, Vendor::IntelTdx]);
        let three = BTreeSet::from([Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro]);
        assert!(seed_private(&envs, &two));
        assert!(!seed_private(&envs, &three));
    }

    fn contributions(tag: u8) -> [[u8; 32]; 3] {
        let mut c = [[0u8; 32]; 3];
        for (e, s) in c.iter_mut().enumerate() {
            let mut x = Xof::new(&[b"test-contribution", &[tag, e as u8]]);
            x.bytes(s);
        }
        c
    }

    #[test]
    fn provisioning_gates_on_the_triad_and_burns_the_nonce() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let mut ledger = NonceLedger::new();
        let mut bad = rig.offers(NONCE, BINS);
        bad.pop();
        assert!(TriadSeed::provision(&pol, &mut ledger, &bad, contributions(0)).is_err());
        let seed =
            TriadSeed::provision(&pol, &mut ledger, &rig.offers(NONCE, BINS), contributions(0))
                .unwrap();
        assert_eq!(seed.envelopes[2].vendor, Vendor::AwsNitro);
        assert_eq!(
            TriadSeed::provision(&pol, &mut ledger, &rig.offers(NONCE, BINS), contributions(1))
                .err(),
            Some(TriadError::ReplayedNonce)
        );
    }

    fn gf2_rank(mut rows: Vec<Vec<u8>>) -> usize {
        let cols = rows.first().map_or(0, |r| r.len());
        let mut rank = 0;
        for c in 0..cols {
            let Some(p) = (rank..rows.len()).find(|&r| rows[r][c] == 1) else {
                continue;
            };
            rows.swap(rank, p);
            for r in 0..rows.len() {
                if r != rank && rows[r][c] == 1 {
                    let pivot = rows[rank].clone();
                    for (a, b) in rows[r].iter_mut().zip(&pivot) {
                        *a ^= b;
                    }
                }
            }
            rank += 1;
        }
        rank
    }

    #[test]
    fn seed_is_uniform_when_any_one_enclave_is_honest() {
        let seed_map = |honest: &[usize]| -> Vec<Vec<u8>> {
            (0..256)
                .map(|bit| {
                    let mut row = Vec::new();
                    for e in 0..3 {
                        if honest.contains(&e) {
                            row.extend((0..256).map(|j| u8::from(j == bit)));
                        }
                    }
                    row
                })
                .collect()
        };
        for honest in [vec![0], vec![1], vec![2], vec![0, 1], vec![0, 1, 2]] {
            assert_eq!(gf2_rank(seed_map(&honest)), 256, "honest {honest:?}");
        }
        assert_eq!(gf2_rank(seed_map(&[])), 0);
    }

    #[test]
    fn seed_byte_is_a_bijection_of_the_honest_share() {
        for (c0, c1) in [(0x00u8, 0x00u8), (0xA5, 0x3C), (0xFF, 0x01)] {
            for honest in 0..3 {
                let mut hits = [0u32; 256];
                for x in 0..=255u8 {
                    let mut sh = [c0, c1, 0];
                    sh.swap(2, honest);
                    sh[honest] = x;
                    hits[(sh[0] ^ sh[1] ^ sh[2]) as usize] += 1;
                }
                assert!(hits.iter().all(|&h| h == 1));
            }
        }
    }

    #[test]
    fn joint_streams_are_sums_and_depend_on_every_share() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let offers = rig.offers(NONCE, BINS);
        let mk = |c| TriadSeed::provision(&pol, &mut NonceLedger::new(), &offers, c).unwrap();
        let base = contributions(3);
        let s = mk(base);
        let m = s.joint_mat(&[b"mask"], 4, 5);
        let v = s.joint_m31(&[b"mask"], 20);
        assert_eq!(m.d, v);
        for e in 0..3 {
            let mut c = base;
            c[e][0] ^= 1;
            let t = mk(c);
            assert_ne!(t.joint_m31(&[b"mask"], 20), v);
            assert_ne!(t.seed(), s.seed());
        }
        let mut coalition = base;
        coalition[2] = [0u8; 32];
        assert_ne!(mk(coalition).joint_m31(&[b"mask"], 20), v);
        assert_ne!(s.xof(&[b"a"]).u64(), s.xof(&[b"b"]).u64());
    }

    #[test]
    fn quorum_2_of_2_and_3_of_5_vendor_diverse_policies_and_concentration_caps() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let offers3 = rig.offers(NONCE, BINS);

        // 2-of-2 across 2 distinct vendors (SNP + TDX) succeeds under QuorumSpec::new(2, 2, 2).
        let spec_2of2 = QuorumSpec::new(2, 2, 2).unwrap().with_max_enclaves(2).with_max_per_vendor(1);
        let q2 = pol.verify_quorum(&offers3[..2], spec_2of2).unwrap();
        assert_eq!(q2.len(), 2);

        // 5-enclave quorum across all 3 vendors (2 SNP + 2 TDX + 1 Nitro) with threshold = 3 and
        // max_per_vendor = 2 guarantees NO single vendor compromise can reach threshold 3.
        let extra_snp = EnclaveOffer {
            evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &[0xD4; 32])),
            shard_pubkey: [0xD4; 32],
        };
        let extra_tdx = EnclaveOffer {
            evidence: rig.tdx(BINS[1], report_data_binding(&NONCE, &[0xE5; 32])),
            shard_pubkey: [0xE5; 32],
        };
        let offers5 = vec![
            offers3[0].clone(),
            offers3[1].clone(),
            offers3[2].clone(),
            extra_snp.clone(),
            extra_tdx,
        ];
        let spec_3of5 = QuorumSpec::new(5, 3, 3)
            .unwrap()
            .with_max_enclaves(5)
            .with_max_per_vendor(2);
        let q5 = pol.verify_quorum(&offers5, spec_3of5).unwrap();
        assert_eq!(q5.len(), 5);

        // Privacy predicate for (3, 5) with max_per_vendor = 2:
        // Any 1 compromised vendor controls <= 2 < 3 enclaves -> PRIVATE.
        for v in [Vendor::AmdSevSnp, Vendor::IntelTdx, Vendor::AwsNitro] {
            let one = BTreeSet::from([v]);
            assert!(quorum_seed_private(&q5, &one, 3), "single vendor {v:?} must not break (3,5)");
        }
        // Compromising SNP (2) + TDX (2) = 4 >= 3 enclaves -> NOT private.
        let snp_tdx = BTreeSet::from([Vendor::AmdSevSnp, Vendor::IntelTdx]);
        assert!(!quorum_seed_private(&q5, &snp_tdx, 3));
        // Compromising SNP (2) + Nitro (1) = 3 >= 3 enclaves -> NOT private.
        let snp_nitro = BTreeSet::from([Vendor::AmdSevSnp, Vendor::AwsNitro]);
        assert!(!quorum_seed_private(&q5, &snp_nitro, 3));

        // Concentration attack: 3 SNP + 1 TDX + 1 Nitro violates max_per_vendor = 2.
        let extra_snp2 = EnclaveOffer {
            evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &[0xF6; 32])),
            shard_pubkey: [0xF6; 32],
        };
        let skewed5 = vec![
            offers3[0].clone(),
            offers3[1].clone(),
            offers3[2].clone(),
            extra_snp,
            extra_snp2,
        ];
        assert_eq!(
            pol.verify_quorum(&skewed5, spec_3of5),
            Err(TriadError::VendorConcentration {
                vendor: Vendor::AmdSevSnp,
                have: 3,
                max: 2,
            })
        );
    }

    #[test]
    fn shamir_threshold_seed_splits_and_reconstructs_from_any_t_subset() {
        let rig = TestRig::new();
        let pol = rig.policy(NONCE, BINS);
        let offers3 = rig.offers(NONCE, BINS);
        let extra_snp = EnclaveOffer {
            evidence: rig.snp(BINS[0], report_data_binding(&NONCE, &[0xD4; 32])),
            shard_pubkey: [0xD4; 32],
        };
        let extra_tdx = EnclaveOffer {
            evidence: rig.tdx(BINS[1], report_data_binding(&NONCE, &[0xE5; 32])),
            shard_pubkey: [0xE5; 32],
        };
        let offers5 = vec![
            offers3[0].clone(),
            offers3[1].clone(),
            offers3[2].clone(),
            extra_snp,
            extra_tdx,
        ];
        let spec = QuorumSpec::new(5, 3, 3).unwrap().with_max_per_vendor(2);
        let contribs: Vec<[u8; 32]> = (0..5u8).map(|i| [0x11u8.wrapping_mul(i + 1); 32]).collect();
        let mut ledger = NonceLedger::new();
        let qseed = QuorumSeed::provision(&pol, &mut ledger, spec, &offers5, contribs).unwrap();
        let want_seed = qseed.seed();

        let shares = qseed.split_threshold_shares(&[0x99u8; 32]).unwrap();
        assert_eq!(shares.len(), 5);

        // Every C(5, 3) = 10 subset of 3 shares must reconstruct `want_seed` byte-for-byte.
        for i in 0..5 {
            for j in (i + 1)..5 {
                for k in (j + 1)..5 {
                    let sub = [shares[i], shares[j], shares[k]];
                    let got = QuorumSeed::reconstruct_threshold_seed(&sub, 3).unwrap();
                    assert_eq!(got, want_seed, "subset ({i},{j},{k}) failed reconstruction");
                }
            }
        }
        // Fewer than `t = 3` shares must be rejected.
        assert_eq!(
            QuorumSeed::reconstruct_threshold_seed(&shares[..2], 3),
            Err(TriadError::ThresholdNotMet { have: 2, need: 3 })
        );
        // Duplicate x-coordinate must be rejected.
        assert_eq!(
            QuorumSeed::reconstruct_threshold_seed(&[shares[0], shares[0], shares[1]], 3),
            Err(TriadError::DuplicateShareIndex(shares[0].0))
        );
        // Replayed nonce on second QuorumSeed::provision must fail.
        assert_eq!(
            QuorumSeed::provision(&pol, &mut ledger, spec, &offers5, vec![[1u8; 32]; 5]).err(),
            Some(TriadError::ReplayedNonce)
        );
    }
}
