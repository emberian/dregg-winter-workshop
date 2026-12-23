// SPDX-License-Identifier: AGPL-3.0-or-later
//! `DRGRDSC1`: conjunctively signed relay descriptors for authenticated hybrid KEM setup.
//!
//! A descriptor is valid only while its inclusive validity interval contains the caller's time and
//! both its strict Ed448 and FIPS 204 ML-DSA-44 signatures verify over the same canonical message.
//! Neither signature is optional: a classical break or a post-quantum break alone is insufficient
//! to substitute a relay key.

use std::fmt;

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey};
use dsig_mldsa::{
    MlDsaLevel, MlDsaSigningKey, ml_dsa_sign_deterministic, ml_dsa_verify,
};

use crate::hornet::WorkerPublicKey;

pub const RELAY_DESCRIPTOR_MAGIC: &[u8; 8] = b"DRGRDSC1";
pub const RELAY_DESCRIPTOR_ED448_SIG_LEN: usize = 114;
pub const RELAY_DESCRIPTOR_MLDSA44_SIG_LEN: usize = 2420;
pub const RELAY_DESCRIPTOR_MLDSA44_PK_LEN: usize = 1312;

/// The protocol role a descriptor authorizes. The byte is part of the signed canonical body.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum RelayRole {
    Hornet = 0,
    Ingress = 1,
    Egress = 2,
}

/// Relay addresses, validity, hybrid KEM key, and both long-term verification keys.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct RelayDescriptor {
    pub role: RelayRole,
    pub listen_addr: String,
    pub not_before_unix_s: u64,
    pub not_after_unix_s: u64,
    pub kem_public: WorkerPublicKey,
    pub ed448_pk: [u8; 57],
    pub mldsa44_pk: [u8; RELAY_DESCRIPTOR_MLDSA44_PK_LEN],
}

impl RelayDescriptor {
    /// Canonical unsigned body: role, `u16le` address length and bytes, validity bounds, the full
    /// hybrid KEM public key, and both signature verification keys. All integers are little-endian.
    pub fn canonical_body(&self) -> Result<Vec<u8>, RelayDescriptorError> {
        let addr = self.listen_addr.as_bytes();
        let addr_len = u16::try_from(addr.len())
            .ok()
            .filter(|_| !addr.is_empty())
            .ok_or(RelayDescriptorError::InvalidAddress)?;
        let mut out = Vec::with_capacity(
            1 + 2 + addr.len() + 8 + 8 + self.kem_public.mlkem768_ek.len() + 56 + 57 + 1312,
        );
        out.push(self.role as u8);
        out.extend_from_slice(&addr_len.to_le_bytes());
        out.extend_from_slice(addr);
        out.extend_from_slice(&self.not_before_unix_s.to_le_bytes());
        out.extend_from_slice(&self.not_after_unix_s.to_le_bytes());
        out.extend_from_slice(&self.kem_public.mlkem768_ek);
        out.extend_from_slice(&self.kem_public.decaf448_pk.compress().0);
        out.extend_from_slice(&self.ed448_pk);
        out.extend_from_slice(&self.mldsa44_pk);
        Ok(out)
    }

    /// The exact message authenticated by both signatures: `"DRGRDSC1" || canonical_body`.
    pub fn signing_message(&self) -> Result<Vec<u8>, RelayDescriptorError> {
        let body = self.canonical_body()?;
        let mut msg = Vec::with_capacity(RELAY_DESCRIPTOR_MAGIC.len() + body.len());
        msg.extend_from_slice(RELAY_DESCRIPTOR_MAGIC);
        msg.extend_from_slice(&body);
        Ok(msg)
    }
}

/// A relay descriptor and its mandatory classical and post-quantum signatures.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedRelayDescriptor {
    pub descriptor: RelayDescriptor,
    pub ed448_signature: [u8; RELAY_DESCRIPTOR_ED448_SIG_LEN],
    pub mldsa44_signature: [u8; RELAY_DESCRIPTOR_MLDSA44_SIG_LEN],
}

impl SignedRelayDescriptor {
    /// Sign the identical `DRGRDSC1` message with both schemes, using an empty ML-DSA context.
    pub fn sign(
        descriptor: RelayDescriptor,
        ed448_sk: &Ed448SigningKey,
        mldsa44_sk: &MlDsaSigningKey,
    ) -> Result<Self, RelayDescriptorError> {
        let msg = descriptor.signing_message()?;
        let ed448_signature = ed448_sk.sign(&msg).0;
        let mldsa44_signature: [u8; RELAY_DESCRIPTOR_MLDSA44_SIG_LEN] =
            ml_dsa_sign_deterministic(mldsa44_sk, &msg, &[])
                .and_then(|sig| sig.try_into().ok())
                .ok_or(RelayDescriptorError::MlDsaSigningFailed)?;
        Ok(Self { descriptor, ed448_signature, mldsa44_signature })
    }

    /// Verify role, inclusive freshness `[not_before, not_after]`, key encoding, and BOTH signatures.
    /// This performs no KEM operation; callers must complete it before constructing any capsule.
    pub fn verify_at(
        &self,
        now_unix_s: u64,
        expected_role: RelayRole,
    ) -> Result<(), RelayDescriptorError> {
        let d = &self.descriptor;
        if d.role != expected_role {
            return Err(RelayDescriptorError::WrongRole);
        }
        // Canonicalize first so non-empty, representable addresses are an authentication invariant.
        let msg = d.signing_message()?;
        if d.not_after_unix_s <= d.not_before_unix_s {
            return Err(RelayDescriptorError::InvalidValidity);
        }
        if now_unix_s < d.not_before_unix_s {
            return Err(RelayDescriptorError::NotYetValid);
        }
        if now_unix_s > d.not_after_unix_s {
            return Err(RelayDescriptorError::Expired);
        }
        if d.kem_public.decaf448_pk.is_identity() {
            return Err(RelayDescriptorError::InvalidKemKey);
        }
        let ed448_pk = Ed448VerifyingKey::from_bytes(d.ed448_pk)
            .map_err(|_| RelayDescriptorError::InvalidEd448Key)?;
        ed448_pk
            .verify_strict(&msg, &Ed448Signature(self.ed448_signature))
            .map_err(|_| RelayDescriptorError::Ed448Signature)?;
        if !ml_dsa_verify(
            MlDsaLevel::MlDsa44,
            &d.mldsa44_pk,
            &msg,
            &[],
            &self.mldsa44_signature,
        ) {
            return Err(RelayDescriptorError::MlDsa44Signature);
        }
        Ok(())
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RelayDescriptorError {
    InvalidAddress,
    InvalidValidity,
    NotYetValid,
    Expired,
    WrongRole,
    InvalidKemKey,
    InvalidEd448Key,
    Ed448Signature,
    MlDsa44Signature,
    MlDsaSigningFailed,
}

impl fmt::Display for RelayDescriptorError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let msg = match self {
            Self::InvalidAddress => "relay descriptor address is empty or too long",
            Self::InvalidValidity => "relay descriptor validity interval is empty",
            Self::NotYetValid => "relay descriptor is not yet valid",
            Self::Expired => "relay descriptor has expired",
            Self::WrongRole => "relay descriptor authorizes a different role",
            Self::InvalidKemKey => "relay descriptor contains an invalid hybrid KEM key",
            Self::InvalidEd448Key => "relay descriptor contains a non-canonical Ed448 key",
            Self::Ed448Signature => "relay descriptor Ed448 signature does not verify",
            Self::MlDsa44Signature => "relay descriptor ML-DSA-44 signature does not verify",
            Self::MlDsaSigningFailed => "ML-DSA-44 descriptor signing failed",
        };
        f.write_str(msg)
    }
}

impl std::error::Error for RelayDescriptorError {}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::hornet::generate_worker_keypair;
    use dsig_mldsa::ml_dsa_keygen_from_seed;

    fn signed(role: RelayRole) -> SignedRelayDescriptor {
        let ed448_sk = Ed448SigningKey::from_seed([7u8; 57]);
        let (mldsa_pk, mldsa_sk) = ml_dsa_keygen_from_seed(MlDsaLevel::MlDsa44, &[9u8; 32]);
        let descriptor = RelayDescriptor {
            role,
            listen_addr: "127.0.0.1:4000".to_owned(),
            not_before_unix_s: 100,
            not_after_unix_s: 200,
            kem_public: generate_worker_keypair().public.clone(),
            ed448_pk: ed448_sk.verifying_key().0,
            mldsa44_pk: mldsa_pk.try_into().unwrap(),
        };
        SignedRelayDescriptor::sign(descriptor, &ed448_sk, &mldsa_sk).unwrap()
    }

    #[test]
    fn descriptor_requires_both_signatures_role_and_inclusive_freshness() {
        let good = signed(RelayRole::Ingress);
        good.verify_at(100, RelayRole::Ingress).unwrap();
        good.verify_at(200, RelayRole::Ingress).unwrap();
        assert_eq!(good.verify_at(99, RelayRole::Ingress), Err(RelayDescriptorError::NotYetValid));
        assert_eq!(good.verify_at(201, RelayRole::Ingress), Err(RelayDescriptorError::Expired));
        assert_eq!(good.verify_at(150, RelayRole::Egress), Err(RelayDescriptorError::WrongRole));

        let mut classical_only = good.clone();
        classical_only.mldsa44_signature[17] ^= 1;
        assert_eq!(
            classical_only.verify_at(150, RelayRole::Ingress),
            Err(RelayDescriptorError::MlDsa44Signature)
        );
        let mut pq_only = good.clone();
        pq_only.ed448_signature[17] ^= 1;
        assert_eq!(
            pq_only.verify_at(150, RelayRole::Ingress),
            Err(RelayDescriptorError::Ed448Signature)
        );
        let mut substituted_key = good;
        substituted_key.descriptor.kem_public = generate_worker_keypair().public.clone();
        assert_eq!(
            substituted_key.verify_at(150, RelayRole::Ingress),
            Err(RelayDescriptorError::Ed448Signature)
        );
    }
}
