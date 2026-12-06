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

use dark_pouw::stream_reinspire::{tau, Q_STREAM};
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

/// Uniform residue below `Q_STREAM` by rejection from a 54-bit mask.
fn uniform_q(next: &mut impl FnMut() -> u64) -> u64 {
    loop {
        let v = next() & ((1u64 << 54) - 1);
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
}
