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
//! An [`QuoteEnvelope`] is the normalized quote: `(vendor, verified_binary_sha384,
//! ephemeral_shard_pubkey, nonce)` signed by the pinned attestation root of that vendor.
//! Turning a native SEV-SNP report, TDX DCAP quote or Nitro attestation document into an
//! envelope (chain validation, TCB checks) belongs to a per-vendor adapter outside this module;
//! the module verifies the envelope against the pinned roots and the measurement allowlist.
//! The networked shard daemon and its client are in [`crate::quorum_net`].
//!
//! `lean/Dreggference/EnclaveQuorum.lean` proves the pinning rules and that, when at least one
//! shard has intact silicon and a pinned measurement, the shares the adversary can read are
//! independent of the secret.

use std::collections::{BTreeMap, BTreeSet};

use dark_pouw::stream_reinspire::{tau, Q_STREAM};
use ed25519_dalek::{Signature, VerifyingKey};
use sha2::{Digest, Sha256, Sha384};
use thiserror::Error;
use zeroize::Zeroize;

use crate::ntt_q;

/// Ring degree of the `Everyday80` `StreamReinsPIRe` profile.
pub const RING_N: usize = 2048;
pub const QUOTE_DOMAIN: &[u8] = b"DRGQUORUM/QUOTE/v1";

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
#[repr(u8)]
pub enum TeeVendor {
    AmdSevSnp = 1,
    IntelTdx = 2,
    AwsNitro = 3,
}

#[derive(Debug, Error, PartialEq, Eq)]
pub enum QuorumError {
    #[error("no pinned attestation root for {0:?}")]
    NoRoot(TeeVendor),
    #[error("quote signature does not verify under the pinned {0:?} root")]
    BadSignature(TeeVendor),
    #[error("measurement is not in the governance allowlist (unverified binary)")]
    UnpinnedMeasurement,
    #[error("quote nonce is not the session nonce")]
    StaleNonce,
    #[error("two quotes carry the same shard key")]
    DuplicateShardKey,
    #[error("{have} distinct vendors attested, {need} required")]
    TooFewVendors { have: usize, need: usize },
    #[error("a share needs {RING_N} coefficients below Q_STREAM")]
    BadShare,
    #[error("quorum needs at least two shards")]
    TooFewShards,
}

/// A normalized attestation quote.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct QuoteEnvelope {
    pub vendor: TeeVendor,
    pub verified_binary_sha384: [u8; 48],
    pub ephemeral_shard_pubkey: [u8; 32],
    pub nonce: [u8; 32],
    pub vendor_signature: [u8; 64],
}

impl QuoteEnvelope {
    pub fn message(&self) -> Vec<u8> {
        let mut m = Vec::with_capacity(QUOTE_DOMAIN.len() + 1 + 48 + 32 + 32);
        m.extend_from_slice(QUOTE_DOMAIN);
        m.push(self.vendor as u8);
        m.extend_from_slice(&self.verified_binary_sha384);
        m.extend_from_slice(&self.ephemeral_shard_pubkey);
        m.extend_from_slice(&self.nonce);
        m
    }
}

/// SHA-384 of a binary, the form the allowlist is keyed by.
pub fn sha384(bytes: &[u8]) -> [u8; 48] {
    Sha384::digest(bytes).into()
}

/// What the client pins: vendor attestation roots, approved binaries, and the vendor floor.
#[derive(Clone, Debug)]
pub struct QuorumPolicy {
    pub vendor_roots: BTreeMap<TeeVendor, [u8; 32]>,
    pub allowed_binaries: BTreeSet<[u8; 48]>,
    pub min_distinct_vendors: usize,
    pub session_nonce: [u8; 32],
}

impl QuorumPolicy {
    pub fn verify_quote(&self, q: &QuoteEnvelope) -> Result<(), QuorumError> {
        let root = self.vendor_roots.get(&q.vendor).ok_or(QuorumError::NoRoot(q.vendor))?;
        let key = VerifyingKey::from_bytes(root).map_err(|_| QuorumError::BadSignature(q.vendor))?;
        key.verify_strict(&q.message(), &Signature::from_bytes(&q.vendor_signature))
            .map_err(|_| QuorumError::BadSignature(q.vendor))?;
        if !self.allowed_binaries.contains(&q.verified_binary_sha384) {
            return Err(QuorumError::UnpinnedMeasurement);
        }
        if q.nonce != self.session_nonce {
            return Err(QuorumError::StaleNonce);
        }
        Ok(())
    }

    /// Accept a set of quotes only if every one verifies, shard keys are distinct, and at least
    /// `min_distinct_vendors` silicon vendors are present. Returns the distinct vendors.
    pub fn verify_quorum(&self, quotes: &[QuoteEnvelope]) -> Result<BTreeSet<TeeVendor>, QuorumError> {
        if quotes.len() < 2 {
            return Err(QuorumError::TooFewShards);
        }
        let mut keys = BTreeSet::new();
        for q in quotes {
            self.verify_quote(q)?;
            if !keys.insert(q.ephemeral_shard_pubkey) {
                return Err(QuorumError::DuplicateShardKey);
            }
        }
        let vendors: BTreeSet<_> = quotes.iter().map(|q| q.vendor).collect();
        if vendors.len() < self.min_distinct_vendors {
            return Err(QuorumError::TooFewVendors { have: vendors.len(), need: self.min_distinct_vendors });
        }
        Ok(vendors)
    }
}

/// Privacy of the key holds unless every shard of an accepted quorum has broken silicon:
/// some shard must belong to a vendor outside `broken`.
pub fn privacy_holds(quotes: &[QuoteEnvelope], broken: &BTreeSet<TeeVendor>) -> bool {
    quotes.iter().any(|q| !broken.contains(&q.vendor))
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
    pub quote: QuoteEnvelope,
    share: Vec<u64>,
}

impl ShardEnclave {
    pub fn provision(quote: QuoteEnvelope, share: Vec<u64>) -> Result<Self, QuorumError> {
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
mod tests {
    use super::*;
    use ed25519_dalek::{Signer, SigningKey};

    struct Rig {
        policy: QuorumPolicy,
        signers: BTreeMap<TeeVendor, SigningKey>,
        binary: [u8; 48],
    }

    fn rig(min: usize) -> Rig {
        let mut signers = BTreeMap::new();
        let mut roots = BTreeMap::new();
        for (i, v) in [TeeVendor::AmdSevSnp, TeeVendor::IntelTdx, TeeVendor::AwsNitro].into_iter().enumerate() {
            let sk = SigningKey::from_bytes(&[0x30 + i as u8; 32]);
            roots.insert(v, sk.verifying_key().to_bytes());
            signers.insert(v, sk);
        }
        let binary = sha384(b"dreggference-shard v1");
        Rig {
            policy: QuorumPolicy {
                vendor_roots: roots,
                allowed_binaries: BTreeSet::from([binary]),
                min_distinct_vendors: min,
                session_nonce: [0x5E; 32],
            },
            signers,
            binary,
        }
    }

    impl Rig {
        fn quote(&self, vendor: TeeVendor, binary: [u8; 48], key: u8) -> QuoteEnvelope {
            let mut q = QuoteEnvelope {
                vendor,
                verified_binary_sha384: binary,
                ephemeral_shard_pubkey: [key; 32],
                nonce: self.policy.session_nonce,
                vendor_signature: [0; 64],
            };
            q.vendor_signature = self.signers[&vendor].sign(&q.message()).to_bytes();
            q
        }
    }

    fn three(r: &Rig) -> Vec<QuoteEnvelope> {
        vec![
            r.quote(TeeVendor::AmdSevSnp, r.binary, 1),
            r.quote(TeeVendor::IntelTdx, r.binary, 2),
            r.quote(TeeVendor::AwsNitro, r.binary, 3),
        ]
    }

    #[test]
    fn three_vendor_quorum_is_accepted() {
        let r = rig(3);
        assert_eq!(r.policy.verify_quorum(&three(&r)).unwrap().len(), 3);
    }

    #[test]
    fn unverified_binary_is_rejected() {
        let r = rig(2);
        let mut q = three(&r);
        q[1] = r.quote(TeeVendor::IntelTdx, sha384(b"patched build"), 2);
        assert_eq!(r.policy.verify_quorum(&q), Err(QuorumError::UnpinnedMeasurement));
    }

    #[test]
    fn single_vendor_set_is_rejected_when_the_floor_is_two_or_three() {
        let one = |r: &Rig| {
            vec![
                r.quote(TeeVendor::AwsNitro, r.binary, 1),
                r.quote(TeeVendor::AwsNitro, r.binary, 2),
                r.quote(TeeVendor::AwsNitro, r.binary, 3),
            ]
        };
        for min in [2, 3] {
            let r = rig(min);
            assert_eq!(
                r.policy.verify_quorum(&one(&r)),
                Err(QuorumError::TooFewVendors { have: 1, need: min })
            );
        }
        assert!(rig(1).policy.verify_quorum(&one(&rig(1))).is_ok());
        let two = vec![rig(3).quote(TeeVendor::AmdSevSnp, rig(3).binary, 1), rig(3).quote(TeeVendor::IntelTdx, rig(3).binary, 2)];
        assert_eq!(rig(3).policy.verify_quorum(&two), Err(QuorumError::TooFewVendors { have: 2, need: 3 }));
    }

    #[test]
    fn forged_stale_and_duplicate_quotes_are_rejected() {
        let r = rig(2);
        let mut q = three(&r);
        q[0].ephemeral_shard_pubkey[0] ^= 1;
        assert!(matches!(r.policy.verify_quorum(&q), Err(QuorumError::BadSignature(TeeVendor::AmdSevSnp))));
        let mut stale = r.quote(TeeVendor::IntelTdx, r.binary, 2);
        stale.nonce = [0; 32];
        stale.vendor_signature = r.signers[&TeeVendor::IntelTdx].sign(&stale.message()).to_bytes();
        assert_eq!(r.policy.verify_quote(&stale), Err(QuorumError::StaleNonce));
        let dup = vec![r.quote(TeeVendor::AmdSevSnp, r.binary, 1), r.quote(TeeVendor::IntelTdx, r.binary, 1)];
        assert_eq!(r.policy.verify_quorum(&dup), Err(QuorumError::DuplicateShardKey));
        // A signature from the wrong vendor's key does not pass.
        let mut wrong = r.quote(TeeVendor::IntelTdx, r.binary, 2);
        wrong.vendor = TeeVendor::AwsNitro;
        assert!(matches!(r.policy.verify_quote(&wrong), Err(QuorumError::BadSignature(_))));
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

        let r = rig(3);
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
        let r = rig(3);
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
