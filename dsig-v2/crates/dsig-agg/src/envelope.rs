//! Native `dsig` Capability & Dependency Envelopes (`BoundEnvelope`).
//!
//! Enforces the L0 / Wide-Anchor Law by API shape: [`verify_envelope`] takes `expected_anchor` and
//! `expected_vk` as explicit caller arguments and refuses any envelope whose bound anchor or
//! verifying-key digest disagrees, preventing envelope-supplied VK substitution.

use dsig_binfield::{BIN_DIGEST_BYTES, BinDigest};
use dsig_field::keccak::{DIGEST_BYTES, DOMAIN_LEAF, Digest, Sponge, hash_leaf};

use crate::sphincs::{Message, PUB_KEY_SIZE, PublicKey};

/// 400-bit `TurboSHAKE256` digest pinning a verifying key or relation descriptor.
pub type VkDigest = Digest;

/// Native claim families carried by a [`BoundEnvelope`].
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum EnvelopeClaim {
    /// Post-quantum hash-signature Keccak batch (`(boundary_root, (public_key, message))` pairs);
    /// `boundary_root` is the root of the batch's `BinPcs` commitment.
    SphincsBatch { boundary_root: BinDigest, entries: Vec<(PublicKey, Message)> },
    /// `Law #1` `PiopIr` relation instance (`(descriptor_pin, public_inputs_digest)`).
    PiopRelation { descriptor_pin: [u8; 32], public_digest: Digest },
    /// Bounded dark coordination clearing (`(admission_root, epoch, tick, volume)`).
    DarkClearing { admission_root: Digest, epoch: [u64; 2], tick: u8, volume: u64 },
}

impl EnvelopeClaim {
    pub fn tag(&self) -> u8 {
        match self {
            EnvelopeClaim::SphincsBatch { .. } => 1,
            EnvelopeClaim::PiopRelation { .. } => 2,
            EnvelopeClaim::DarkClearing { .. } => 3,
        }
    }

    /// Canonical 400-bit digest of the claim statement.
    pub fn statement_digest(&self) -> Digest {
        let mut s = Sponge::new(12);
        s.absorb(b"dsig-v2/envelope-claim/v1");
        s.absorb(&[self.tag()]);
        match self {
            EnvelopeClaim::SphincsBatch { boundary_root, entries } => {
                s.absorb(boundary_root);
                s.absorb(&(entries.len() as u64).to_le_bytes());
                for (pk, msg) in entries {
                    s.absorb(&pk.to_bytes());
                    s.absorb(msg);
                }
            }
            EnvelopeClaim::PiopRelation { descriptor_pin, public_digest } => {
                s.absorb(descriptor_pin);
                s.absorb(public_digest);
            }
            EnvelopeClaim::DarkClearing { admission_root, epoch, tick, volume } => {
                s.absorb(admission_root);
                s.absorb(&epoch[0].to_le_bytes());
                s.absorb(&epoch[1].to_le_bytes());
                s.absorb(&[*tick]);
                s.absorb(&volume.to_le_bytes());
            }
        }
        let mut out = [0u8; DIGEST_BYTES];
        s.finalize_into(DOMAIN_LEAF, &mut out);
        out
    }
}

/// A native `dsig` capability/dependency envelope anchored to a wide 400-bit commitment and a
/// caller-pinned `VkDigest`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BoundEnvelope {
    pub anchor: Digest,
    pub vk_digest: VkDigest,
    pub claim: EnvelopeClaim,
    pub proof_bytes: Vec<u8>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EnvelopeError {
    AnchorMismatch,
    VkMismatch,
    EmptyBatch,
    DuplicateOrUnsortedEntries,
    ProofTooLarge,
    ProofRejected,
    Encoding,
}

/// Maximum proof payload accepted in a single envelope (`2 MiB`).
pub const MAX_ENVELOPE_PROOF_BYTES: usize = 2 << 20;

/// Compute the canonical `VkDigest` for a `SphincsBatch` verifier configuration.
pub fn sphincs_batch_vk() -> VkDigest {
    hash_leaf(b"dsig-v2/vk/sphincs-keccak24-binpcs/v1")
}

/// Compute the canonical `VkDigest` for a pinned `PiopIr` descriptor.
pub fn piop_relation_vk(descriptor_pin: &[u8; 32]) -> VkDigest {
    let mut buf = b"dsig-v2/vk/piop-whir/v1".to_vec();
    buf.extend_from_slice(descriptor_pin);
    hash_leaf(&buf)
}

/// Canonicalize (sort and deduplicate) `(PublicKey, Message)` signature claims.
pub fn canonicalize_sphincs_entries(mut entries: Vec<(PublicKey, Message)>) -> Vec<(PublicKey, Message)> {
    entries.sort_unstable();
    entries.dedup();
    entries
}

impl BoundEnvelope {
    /// Binding digest over `(anchor, vk_digest, claim)`.
    pub fn binding_digest(&self) -> Digest {
        let mut s = Sponge::new(12);
        s.absorb(b"dsig-v2/bound-envelope/v1");
        s.absorb(&self.anchor);
        s.absorb(&self.vk_digest);
        s.absorb(&self.claim.statement_digest());
        let mut out = [0u8; DIGEST_BYTES];
        s.finalize_into(DOMAIN_LEAF, &mut out);
        out
    }

    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::new();
        out.extend_from_slice(&self.anchor);
        out.extend_from_slice(&self.vk_digest);
        out.push(self.claim.tag());
        match &self.claim {
            EnvelopeClaim::SphincsBatch { boundary_root, entries } => {
                out.extend_from_slice(boundary_root);
                out.extend_from_slice(&(entries.len() as u32).to_le_bytes());
                for (pk, msg) in entries {
                    out.extend_from_slice(&pk.to_bytes());
                    out.extend_from_slice(msg);
                }
            }
            EnvelopeClaim::PiopRelation { descriptor_pin, public_digest } => {
                out.extend_from_slice(descriptor_pin);
                out.extend_from_slice(public_digest);
            }
            EnvelopeClaim::DarkClearing { admission_root, epoch, tick, volume } => {
                out.extend_from_slice(admission_root);
                out.extend_from_slice(&epoch[0].to_le_bytes());
                out.extend_from_slice(&epoch[1].to_le_bytes());
                out.push(*tick);
                out.extend_from_slice(&volume.to_le_bytes());
            }
        }
        out.extend_from_slice(&(self.proof_bytes.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.proof_bytes);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, EnvelopeError> {
        let mut at = 0usize;
        let mut take = |n: usize| -> Result<&[u8], EnvelopeError> {
            let end = at.checked_add(n).filter(|&e| e <= bytes.len()).ok_or(EnvelopeError::Encoding)?;
            let s = &bytes[at..end];
            at = end;
            Ok(s)
        };
        let anchor: Digest = take(DIGEST_BYTES)?.try_into().unwrap();
        let vk_digest: VkDigest = take(DIGEST_BYTES)?.try_into().unwrap();
        let tag = take(1)?[0];
        let claim = match tag {
            1 => {
                let boundary_root: BinDigest = take(BIN_DIGEST_BYTES)?.try_into().unwrap();
                let n = u32::from_le_bytes(take(4)?.try_into().unwrap()) as usize;
                if n > 65_536 {
                    return Err(EnvelopeError::Encoding);
                }
                let mut entries = Vec::with_capacity(n);
                for _ in 0..n {
                    let pk_b: [u8; PUB_KEY_SIZE] = take(PUB_KEY_SIZE)?.try_into().unwrap();
                    let msg: Message = take(32)?.try_into().unwrap();
                    entries.push((PublicKey::from_bytes(&pk_b), msg));
                }
                EnvelopeClaim::SphincsBatch { boundary_root, entries }
            }
            2 => {
                let descriptor_pin: [u8; 32] = take(32)?.try_into().unwrap();
                let public_digest: Digest = take(DIGEST_BYTES)?.try_into().unwrap();
                EnvelopeClaim::PiopRelation { descriptor_pin, public_digest }
            }
            3 => {
                let admission_root: Digest = take(DIGEST_BYTES)?.try_into().unwrap();
                let e0 = u64::from_le_bytes(take(8)?.try_into().unwrap());
                let e1 = u64::from_le_bytes(take(8)?.try_into().unwrap());
                let tick = take(1)?[0];
                let volume = u64::from_le_bytes(take(8)?.try_into().unwrap());
                EnvelopeClaim::DarkClearing { admission_root, epoch: [e0, e1], tick, volume }
            }
            _ => return Err(EnvelopeError::Encoding),
        };
        let plen = u32::from_le_bytes(take(4)?.try_into().unwrap()) as usize;
        if plen > MAX_ENVELOPE_PROOF_BYTES {
            return Err(EnvelopeError::ProofTooLarge);
        }
        let proof_bytes = take(plen)?.to_vec();
        if at != bytes.len() {
            return Err(EnvelopeError::Encoding);
        }
        Ok(Self { anchor, vk_digest, claim, proof_bytes })
    }
}

/// Verify `env` against caller-supplied `expected_anchor` and `expected_vk` (L0 law), then invoke
/// `verifier(binding_digest, claim, proof_bytes)`.
pub fn verify_envelope(
    expected_anchor: &Digest,
    expected_vk: &VkDigest,
    env: &BoundEnvelope,
    verifier: impl FnOnce(&Digest, &EnvelopeClaim, &[u8]) -> bool,
) -> Result<(), EnvelopeError> {
    if &env.anchor != expected_anchor {
        return Err(EnvelopeError::AnchorMismatch);
    }
    if &env.vk_digest != expected_vk {
        return Err(EnvelopeError::VkMismatch);
    }
    if env.proof_bytes.len() > MAX_ENVELOPE_PROOF_BYTES {
        return Err(EnvelopeError::ProofTooLarge);
    }
    if let EnvelopeClaim::SphincsBatch { entries, .. } = &env.claim {
        if entries.is_empty() {
            return Err(EnvelopeError::EmptyBatch);
        }
        if entries.windows(2).any(|w| w[0] >= w[1]) {
            return Err(EnvelopeError::DuplicateOrUnsortedEntries);
        }
    }
    let binding = env.binding_digest();
    if verifier(&binding, &env.claim, &env.proof_bytes) {
        Ok(())
    } else {
        Err(EnvelopeError::ProofRejected)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn caller_anchor_and_vk_enforced_and_encoding_strict() {
        let anchor = hash_leaf(b"state-anchor");
        let vk = sphincs_batch_vk();
        let entries = canonicalize_sphincs_entries(vec![
            (PublicKey { pk_seed: [2; 16], root: [3; 16] }, [9; 32]),
            (PublicKey { pk_seed: [1; 16], root: [4; 16] }, [8; 32]),
            (PublicKey { pk_seed: [2; 16], root: [3; 16] }, [9; 32]),
        ]);
        assert_eq!(entries.len(), 2);
        let env = BoundEnvelope {
            anchor,
            vk_digest: vk,
            claim: EnvelopeClaim::SphincsBatch { boundary_root: [0x55; BIN_DIGEST_BYTES], entries },
            proof_bytes: vec![0xAA; 64],
        };
        let raw = env.to_bytes();
        let dec = BoundEnvelope::from_bytes(&raw).unwrap();
        assert_eq!(dec, env);

        assert_eq!(verify_envelope(&anchor, &vk, &dec, |_, _, p| p.len() == 64), Ok(()));
        let mut wrong_vk = vk;
        wrong_vk[0] ^= 1;
        assert_eq!(verify_envelope(&anchor, &wrong_vk, &dec, |_, _, _| true), Err(EnvelopeError::VkMismatch));
        let mut wrong_anchor = anchor;
        wrong_anchor[0] ^= 1;
        assert_eq!(verify_envelope(&wrong_anchor, &vk, &dec, |_, _, _| true), Err(EnvelopeError::AnchorMismatch));

        let mut trailing = raw.clone();
        trailing.push(0);
        assert_eq!(BoundEnvelope::from_bytes(&trailing), Err(EnvelopeError::Encoding));
    }
}
