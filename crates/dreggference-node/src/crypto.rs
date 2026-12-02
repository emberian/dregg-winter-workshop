// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Confidential 3-of-3 threshold prompt encryption, signed custodian partial decryption shares,
//! and authenticated user response encryption derived directly from Solana Ed25519 keypairs.
//!
//! Each Solana Ed25519 public key maps birationally to a Curve25519 Montgomery point (`X25519`),
//! so users encrypt directly to the on-chain `[[u8; 32]; 3]` custodian committee pubkeys with zero
//! external PKI. Prompt recovery requires all 3 custodians' signed partial keystream shares (any
//! 2-of-3 subset observes uniformly random bytes).

use curve25519_dalek::constants::X25519_BASEPOINT;
use curve25519_dalek::edwards::CompressedEdwardsY;
use curve25519_dalek::montgomery::MontgomeryPoint;
use dreggference_wire::keccak::TurboShake256;
use ed25519_dalek::{Signature, Signer as EdSigner, SigningKey, VerifyingKey};
use sha2::{Digest, Sha512};
use solana_keypair::Keypair;
use thiserror::Error;

pub const PROMPT_ENVELOPE_MAGIC: [u8; 4] = *b"DFCT";
pub const RESPONSE_ENVELOPE_MAGIC: [u8; 4] = *b"DFRS";
pub const ENVELOPE_VERSION: u8 = 1;
pub const PROMPT_ENVELOPE_OVERHEAD: usize = 4 + 1 + 32 + 16; // 53 bytes
pub const RESPONSE_ENVELOPE_OVERHEAD: usize = 4 + 1 + 32 + 16; // 53 bytes

const DS_PROMPT_SHARE: u8 = 0x41;
const DS_PROMPT_AEAD: u8 = 0x42;
const DS_CUSTODY_SIG: u8 = 0x43;
const DS_RESPONSE_KDF: u8 = 0x44;
const DS_RESPONSE_AEAD: u8 = 0x45;

#[derive(Debug, Error, Clone, PartialEq, Eq)]
pub enum CryptoError {
    #[error("invalid Ed25519 public key (not on curve)")]
    InvalidPublicKey,
    #[error("low-order Curve25519 shared secret rejected")]
    LowOrderPoint,
    #[error("malformed ciphertext envelope")]
    MalformedEnvelope,
    #[error("invalid custodian index or duplicate committee share")]
    InvalidCommitteeShares,
    #[error("custodian partial decryption signature verification failed")]
    InvalidCustodySignature,
    #[error("ciphertext authentication tag mismatch")]
    AuthenticationFailed,
    #[error("custodian keypair is not in the assigned 3-custodian committee")]
    NotInCommittee,
}

/// Convert a Solana Ed25519 public key to its birationally equivalent Curve25519 Montgomery point.
pub fn ed25519_pk_to_montgomery(pk: &[u8; 32]) -> Result<MontgomeryPoint, CryptoError> {
    let ed = CompressedEdwardsY(*pk)
        .decompress()
        .ok_or(CryptoError::InvalidPublicKey)?;
    Ok(ed.to_montgomery())
}

/// Derive the RFC 8032 clamped X25519 secret scalar bytes from a Solana Ed25519 keypair seed.
pub fn keypair_to_x25519_secret(kp: &Keypair) -> [u8; 32] {
    let raw = kp.to_bytes();
    let hash = Sha512::digest(&raw[..32]);
    let mut sk = [0u8; 32];
    sk.copy_from_slice(&hash[..32]);
    sk
}

/// Extract an `ed25519-dalek` [`SigningKey`] from a Solana [`Keypair`].
pub fn keypair_to_signing_key(kp: &Keypair) -> SigningKey {
    let raw = kp.to_bytes();
    let seed: [u8; 32] = raw[..32].try_into().expect("64-byte keypair");
    SigningKey::from_bytes(&seed)
}

fn x25519_ecdh(secret_bytes: [u8; 32], peer: &MontgomeryPoint) -> Result<[u8; 32], CryptoError> {
    let shared = peer.mul_clamped(secret_bytes).to_bytes();
    if shared.iter().all(|&b| b == 0) {
        return Err(CryptoError::LowOrderPoint);
    }
    Ok(shared)
}

fn ct_eq_16(a: &[u8; 16], b: &[u8; 16]) -> bool {
    let mut diff = 0u8;
    for i in 0..16 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

/// Deterministic per-custodian additive keystream + MAC-key share bound to `(idx, custodian_pk, model_id, E, shared_i)`.
fn derive_custodian_mask(
    committee_idx: u8,
    custodian_pk: &[u8; 32],
    model_id: u64,
    ephem_pk: &[u8; 32],
    shared: &[u8; 32],
    pt_len: usize,
) -> (Vec<u8>, [u8; 32]) {
    let mut xof = TurboShake256::new(DS_PROMPT_SHARE);
    xof.absorb(b"dreggference/prompt-share/v1")
        .absorb(&[committee_idx])
        .absorb(custodian_pk)
        .absorb_u64(model_id)
        .absorb(ephem_pk)
        .absorb(shared)
        .absorb_u64(pt_len as u64);
    let mut stream = xof.reader();
    let mut mac_share = [0u8; 32];
    for b in &mut mac_share {
        *b = stream.next_byte();
    }
    let mut pad = vec![0u8; pt_len];
    for b in &mut pad {
        *b = stream.next_byte();
    }
    (pad, mac_share)
}

fn compute_prompt_tag(
    mac_key: &[u8; 32],
    model_id: u64,
    committee: &[[u8; 32]; 3],
    ephem_pk: &[u8; 32],
    ciphertext: &[u8],
) -> [u8; 16] {
    let mut h = TurboShake256::new(DS_PROMPT_AEAD);
    h.absorb(b"dreggference/prompt-aead/v1")
        .absorb(mac_key)
        .absorb(&[ENVELOPE_VERSION])
        .absorb_u64(model_id);
    for pk in committee {
        h.absorb(pk);
    }
    h.absorb(ephem_pk)
        .absorb_u64(ciphertext.len() as u64)
        .absorb(ciphertext);
    let d = h.digest32();
    d[..16].try_into().unwrap()
}

/// Compact encrypted prompt envelope carried inline in `PromptJob.prompt_data` (53 B overhead).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PromptCiphertext {
    pub ephem_pk: [u8; 32],
    pub tag: [u8; 16],
    pub ciphertext: Vec<u8>,
}

impl PromptCiphertext {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(PROMPT_ENVELOPE_OVERHEAD + self.ciphertext.len());
        out.extend_from_slice(&PROMPT_ENVELOPE_MAGIC);
        out.push(ENVELOPE_VERSION);
        out.extend_from_slice(&self.ephem_pk);
        out.extend_from_slice(&self.tag);
        out.extend_from_slice(&self.ciphertext);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CryptoError> {
        if bytes.len() < PROMPT_ENVELOPE_OVERHEAD {
            return Err(CryptoError::MalformedEnvelope);
        }
        if bytes[0..4] != PROMPT_ENVELOPE_MAGIC || bytes[4] != ENVELOPE_VERSION {
            return Err(CryptoError::MalformedEnvelope);
        }
        let ephem_pk: [u8; 32] = bytes[5..37].try_into().unwrap();
        let tag: [u8; 16] = bytes[37..53].try_into().unwrap();
        let ciphertext = bytes[53..].to_vec();
        Ok(Self {
            ephem_pk,
            tag,
            ciphertext,
        })
    }
}

/// Encrypt a confidential prompt under 3-of-3 additive threshold encryption to the active
/// 3-custodian committee pubkeys.
///
/// Order-invariant with respect to `committee` sorting? No — `committee` order matches the
/// canonical on-chain `PromptJob.committee` order (or sorted pubkeys when encrypted pre-submission
/// for a 3-custodian pool, in which case custodians match by pubkey!).
/// To support BOTH pre-submission (unknown permutation of the 3 active custodians) AND exact
/// committee order seamlessly, we sort the 3 pubkeys internally before deriving indices `0, 1, 2`.
pub fn canonical_committee_order(committee: &[[u8; 32]; 3]) -> [[u8; 32]; 3] {
    let mut sorted = *committee;
    sorted.sort();
    sorted
}

pub fn encrypt_prompt_for_committee(
    committee: &[[u8; 32]; 3],
    model_id: u64,
    plaintext: &[u8],
    ephem_secret: [u8; 32],
) -> Result<PromptCiphertext, CryptoError> {
    let ordered = canonical_committee_order(committee);
    let ephem_pk = X25519_BASEPOINT.mul_clamped(ephem_secret).to_bytes();

    let mut combined_pad = vec![0u8; plaintext.len()];
    let mut combined_mac = [0u8; 32];

    for (idx, pk) in ordered.iter().enumerate() {
        let peer_mont = ed25519_pk_to_montgomery(pk)?;
        let shared = x25519_ecdh(ephem_secret, &peer_mont)?;
        let (pad, mac_share) =
            derive_custodian_mask(idx as u8, pk, model_id, &ephem_pk, &shared, plaintext.len());
        for (dst, src) in combined_pad.iter_mut().zip(&pad) {
            *dst ^= *src;
        }
        for (dst, src) in combined_mac.iter_mut().zip(&mac_share) {
            *dst ^= *src;
        }
    }

    let ciphertext: Vec<u8> = plaintext
        .iter()
        .zip(&combined_pad)
        .map(|(p, k)| p ^ k)
        .collect();
    let tag = compute_prompt_tag(&combined_mac, model_id, &ordered, &ephem_pk, &ciphertext);

    Ok(PromptCiphertext {
        ephem_pk,
        tag,
        ciphertext,
    })
}

/// Signed partial decryption share produced by one bonded custodian for a specific `PromptJob`.
#[derive(Clone, Debug, PartialEq, Eq, serde::Serialize, serde::Deserialize)]
pub struct CustodyPartialShare {
    pub job_id: u64,
    pub model_id: u64,
    pub committee_idx: u8,
    pub custodian_pk: [u8; 32],
    pub ephem_pk: [u8; 32],
    pub partial_pad: Vec<u8>,
    pub partial_mac_share: [u8; 32],
    pub signature: Vec<u8>,
}

fn custody_share_signing_digest(
    job_id: u64,
    model_id: u64,
    committee_idx: u8,
    custodian_pk: &[u8; 32],
    ephem_pk: &[u8; 32],
    partial_pad: &[u8],
    partial_mac_share: &[u8; 32],
) -> [u8; 32] {
    let mut h = TurboShake256::new(DS_CUSTODY_SIG);
    h.absorb(b"dreggference/custody-partial-sig/v1")
        .absorb_u64(job_id)
        .absorb_u64(model_id)
        .absorb(&[committee_idx])
        .absorb(custodian_pk)
        .absorb(ephem_pk)
        .absorb_u64(partial_pad.len() as u64)
        .absorb(partial_pad)
        .absorb(partial_mac_share);
    h.digest32()
}

/// Compute and Ed25519-sign one custodian's deterministic partial decryption share.
pub fn compute_custody_partial_share(
    custodian_kp: &Keypair,
    committee: &[[u8; 32]; 3],
    job_id: u64,
    model_id: u64,
    envelope: &PromptCiphertext,
) -> Result<CustodyPartialShare, CryptoError> {
    let ordered = canonical_committee_order(committee);
    let my_pk: [u8; 32] = custodian_kp.to_bytes()[32..64].try_into().unwrap();
    let committee_idx = ordered
        .iter()
        .position(|pk| pk == &my_pk)
        .ok_or(CryptoError::NotInCommittee)? as u8;

    let sk = keypair_to_x25519_secret(custodian_kp);
    let ephem_point = MontgomeryPoint(envelope.ephem_pk);
    let shared = x25519_ecdh(sk, &ephem_point)?;
    let (partial_pad, partial_mac_share) = derive_custodian_mask(
        committee_idx,
        &my_pk,
        model_id,
        &envelope.ephem_pk,
        &shared,
        envelope.ciphertext.len(),
    );

    let digest = custody_share_signing_digest(
        job_id,
        model_id,
        committee_idx,
        &my_pk,
        &envelope.ephem_pk,
        &partial_pad,
        &partial_mac_share,
    );
    let signing_key = keypair_to_signing_key(custodian_kp);
    let sig = signing_key.sign(&digest);

    Ok(CustodyPartialShare {
        job_id,
        model_id,
        committee_idx,
        custodian_pk: my_pk,
        ephem_pk: envelope.ephem_pk,
        partial_pad,
        partial_mac_share,
        signature: sig.to_bytes().to_vec(),
    })
}

/// Verify an Ed25519-signed [`CustodyPartialShare`] against the canonical committee pubkey.
pub fn verify_custody_partial_share(
    share: &CustodyPartialShare,
    committee: &[[u8; 32]; 3],
    job_id: u64,
    model_id: u64,
    envelope: &PromptCiphertext,
) -> Result<(), CryptoError> {
    let ordered = canonical_committee_order(committee);
    let idx = share.committee_idx as usize;
    if idx >= 3 || ordered[idx] != share.custodian_pk {
        return Err(CryptoError::InvalidCommitteeShares);
    }
    if share.job_id != job_id
        || share.model_id != model_id
        || share.ephem_pk != envelope.ephem_pk
        || share.partial_pad.len() != envelope.ciphertext.len()
    {
        return Err(CryptoError::InvalidCommitteeShares);
    }
    verify_share_signature(share)
}

pub fn verify_share_signature(share: &CustodyPartialShare) -> Result<(), CryptoError> {
    if share.committee_idx >= 3 {
        return Err(CryptoError::InvalidCommitteeShares);
    }
    let vk =
        VerifyingKey::from_bytes(&share.custodian_pk).map_err(|_| CryptoError::InvalidPublicKey)?;
    let sig_arr: [u8; 64] = share
        .signature
        .as_slice()
        .try_into()
        .map_err(|_| CryptoError::InvalidCustodySignature)?;
    let sig = Signature::from_bytes(&sig_arr);
    let digest = custody_share_signing_digest(
        share.job_id,
        share.model_id,
        share.committee_idx,
        &share.custodian_pk,
        &share.ephem_pk,
        &share.partial_pad,
        &share.partial_mac_share,
    );
    vk.verify_strict(&digest, &sig)
        .map_err(|_| CryptoError::InvalidCustodySignature)
}

/// Combine all 3 verified [`CustodyPartialShare`]s to recover and authenticate the prompt plaintext.
pub fn combine_custody_shares(
    committee: &[[u8; 32]; 3],
    job_id: u64,
    model_id: u64,
    envelope: &PromptCiphertext,
    shares: &[CustodyPartialShare],
) -> Result<Vec<u8>, CryptoError> {
    if shares.len() != 3 {
        return Err(CryptoError::InvalidCommitteeShares);
    }
    let ordered = canonical_committee_order(committee);
    let mut seen = [false; 3];
    let mut combined_pad = vec![0u8; envelope.ciphertext.len()];
    let mut combined_mac = [0u8; 32];

    for share in shares {
        verify_custody_partial_share(share, committee, job_id, model_id, envelope)?;
        let idx = share.committee_idx as usize;
        if seen[idx] {
            return Err(CryptoError::InvalidCommitteeShares);
        }
        seen[idx] = true;
        for (dst, src) in combined_pad.iter_mut().zip(&share.partial_pad) {
            *dst ^= *src;
        }
        for (dst, src) in combined_mac.iter_mut().zip(&share.partial_mac_share) {
            *dst ^= *src;
        }
    }
    if seen != [true, true, true] {
        return Err(CryptoError::InvalidCommitteeShares);
    }

    let expected_tag = compute_prompt_tag(
        &combined_mac,
        model_id,
        &ordered,
        &envelope.ephem_pk,
        &envelope.ciphertext,
    );
    if !ct_eq_16(&expected_tag, &envelope.tag) {
        return Err(CryptoError::AuthenticationFailed);
    }

    Ok(envelope
        .ciphertext
        .iter()
        .zip(&combined_pad)
        .map(|(c, k)| c ^ k)
        .collect())
}

/// Compact authenticated completion envelope carried inline in `PromptJob.response_data` (53 B overhead).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ResponseCiphertext {
    pub ephem_pk: [u8; 32],
    pub tag: [u8; 16],
    pub ciphertext: Vec<u8>,
}

impl ResponseCiphertext {
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(RESPONSE_ENVELOPE_OVERHEAD + self.ciphertext.len());
        out.extend_from_slice(&RESPONSE_ENVELOPE_MAGIC);
        out.push(ENVELOPE_VERSION);
        out.extend_from_slice(&self.ephem_pk);
        out.extend_from_slice(&self.tag);
        out.extend_from_slice(&self.ciphertext);
        out
    }

    pub fn from_bytes(bytes: &[u8]) -> Result<Self, CryptoError> {
        if bytes.len() < RESPONSE_ENVELOPE_OVERHEAD {
            return Err(CryptoError::MalformedEnvelope);
        }
        if bytes[0..4] != RESPONSE_ENVELOPE_MAGIC || bytes[4] != ENVELOPE_VERSION {
            return Err(CryptoError::MalformedEnvelope);
        }
        let ephem_pk: [u8; 32] = bytes[5..37].try_into().unwrap();
        let tag: [u8; 16] = bytes[37..53].try_into().unwrap();
        let ciphertext = bytes[53..].to_vec();
        Ok(Self {
            ephem_pk,
            tag,
            ciphertext,
        })
    }
}

fn derive_response_stream(
    job_id: u64,
    model_id: u64,
    user_pk: &[u8; 32],
    ephem_pk: &[u8; 32],
    shared: &[u8; 32],
    len: usize,
) -> (Vec<u8>, [u8; 32]) {
    let mut xof = TurboShake256::new(DS_RESPONSE_KDF);
    xof.absorb(b"dreggference/response-kdf/v1")
        .absorb_u64(job_id)
        .absorb_u64(model_id)
        .absorb(user_pk)
        .absorb(ephem_pk)
        .absorb(shared)
        .absorb_u64(len as u64);
    let mut stream = xof.reader();
    let mut mac_key = [0u8; 32];
    for b in &mut mac_key {
        *b = stream.next_byte();
    }
    let mut pad = vec![0u8; len];
    for b in &mut pad {
        *b = stream.next_byte();
    }
    (pad, mac_key)
}

fn compute_response_tag(
    mac_key: &[u8; 32],
    job_id: u64,
    model_id: u64,
    user_pk: &[u8; 32],
    ephem_pk: &[u8; 32],
    ciphertext: &[u8],
) -> [u8; 16] {
    let mut h = TurboShake256::new(DS_RESPONSE_AEAD);
    h.absorb(b"dreggference/response-aead/v1")
        .absorb(mac_key)
        .absorb(&[ENVELOPE_VERSION])
        .absorb_u64(job_id)
        .absorb_u64(model_id)
        .absorb(user_pk)
        .absorb(ephem_pk)
        .absorb_u64(ciphertext.len() as u64)
        .absorb(ciphertext);
    let d = h.digest32();
    d[..16].try_into().unwrap()
}

/// Encrypt a model completion directly to the requesting user's Solana public key, binding
/// immutable `(job_id, model_id, user_pk)` into the AEAD associated data so decryption stays
/// valid even after an erasure state transition advances `job.settled_root`.
pub fn encrypt_response_for_user(
    user_pk: &[u8; 32],
    job_id: u64,
    model_id: u64,
    plaintext: &[u8],
    ephem_secret: [u8; 32],
) -> Result<ResponseCiphertext, CryptoError> {
    let ephem_pk = X25519_BASEPOINT.mul_clamped(ephem_secret).to_bytes();
    let user_mont = ed25519_pk_to_montgomery(user_pk)?;
    let shared = x25519_ecdh(ephem_secret, &user_mont)?;
    let (pad, mac_key) = derive_response_stream(
        job_id,
        model_id,
        user_pk,
        &ephem_pk,
        &shared,
        plaintext.len(),
    );
    let ciphertext: Vec<u8> = plaintext.iter().zip(&pad).map(|(p, k)| p ^ k).collect();
    let tag = compute_response_tag(&mac_key, job_id, model_id, user_pk, &ephem_pk, &ciphertext);
    Ok(ResponseCiphertext {
        ephem_pk,
        tag,
        ciphertext,
    })
}

/// Decrypt and authenticate a [`ResponseCiphertext`] using the user's Solana [`Keypair`].
pub fn decrypt_response_as_user(
    user_kp: &Keypair,
    job_id: u64,
    model_id: u64,
    envelope: &ResponseCiphertext,
) -> Result<Vec<u8>, CryptoError> {
    let user_pk: [u8; 32] = user_kp.to_bytes()[32..64].try_into().unwrap();
    let sk = keypair_to_x25519_secret(user_kp);
    let shared = x25519_ecdh(sk, &MontgomeryPoint(envelope.ephem_pk))?;
    let (pad, mac_key) = derive_response_stream(
        job_id,
        model_id,
        &user_pk,
        &envelope.ephem_pk,
        &shared,
        envelope.ciphertext.len(),
    );
    let expected = compute_response_tag(
        &mac_key,
        job_id,
        model_id,
        &user_pk,
        &envelope.ephem_pk,
        &envelope.ciphertext,
    );
    if !ct_eq_16(&expected, &envelope.tag) {
        return Err(CryptoError::AuthenticationFailed);
    }
    Ok(envelope
        .ciphertext
        .iter()
        .zip(&pad)
        .map(|(c, k)| c ^ k)
        .collect())
}

/// Deterministically derive a fresh 32-byte secret scalar seed from a domain, keypair, and nonce.
pub fn derive_ephem_secret(domain: &[u8], kp: &Keypair, salt: &[u8]) -> [u8; 32] {
    let mut h = TurboShake256::new(0x46);
    h.absorb(domain).absorb(&kp.to_bytes()[..32]).absorb(salt);
    h.digest32()
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn roundtrip_threshold_prompt_and_response_crypto() {
        let user = Keypair::new();
        let c0 = Keypair::new();
        let c1 = Keypair::new();
        let c2 = Keypair::new();
        let committee = [
            c0.to_bytes()[32..64].try_into().unwrap(),
            c1.to_bytes()[32..64].try_into().unwrap(),
            c2.to_bytes()[32..64].try_into().unwrap(),
        ];
        // Also test shuffled committee order!
        let shuffled = [committee[2], committee[0], committee[1]];
        let prompt = b"Confidential query: summarize Q4 risk exposure without leaking inputs.";
        let env = encrypt_prompt_for_committee(&committee, 7, prompt, [0x42; 32]).unwrap();
        let wire = env.to_bytes();
        let parsed = PromptCiphertext::from_bytes(&wire).unwrap();

        let s0 = compute_custody_partial_share(&c0, &shuffled, 11, 7, &parsed).unwrap();
        let s1 = compute_custody_partial_share(&c1, &shuffled, 11, 7, &parsed).unwrap();
        let s2 = compute_custody_partial_share(&c2, &shuffled, 11, 7, &parsed).unwrap();

        let recovered = combine_custody_shares(
            &shuffled,
            11,
            7,
            &parsed,
            &[s2.clone(), s0.clone(), s1.clone()],
        )
        .unwrap();
        assert_eq!(recovered, prompt);

        // 2-of-3 shares MUST be rejected
        assert_eq!(
            combine_custody_shares(&shuffled, 11, 7, &parsed, &[s0.clone(), s1.clone()]),
            Err(CryptoError::InvalidCommitteeShares)
        );

        // Tampering with 1 byte of a partial share MUST fail signature verification
        let mut tampered_share = s0.clone();
        tampered_share.partial_pad[0] ^= 0x01;
        assert_eq!(
            combine_custody_shares(&shuffled, 11, 7, &parsed, &[tampered_share, s1, s2]),
            Err(CryptoError::InvalidCustodySignature)
        );

        // Response encryption & decryption
        let user_pk: [u8; 32] = user.to_bytes()[32..64].try_into().unwrap();
        let completion = b"Encrypted confidential completion: risk is within bounds.";
        let resp_env = encrypt_response_for_user(&user_pk, 11, 7, completion, [0x77; 32]).unwrap();
        let resp_wire = resp_env.to_bytes();
        let resp_parsed = ResponseCiphertext::from_bytes(&resp_wire).unwrap();

        let dec = decrypt_response_as_user(&user, 11, 7, &resp_parsed).unwrap();
        assert_eq!(dec, completion);

        // Wrong user key MUST fail
        let wrong_user = Keypair::new();
        assert_eq!(
            decrypt_response_as_user(&wrong_user, 11, 7, &resp_parsed),
            Err(CryptoError::AuthenticationFailed)
        );

        // Wrong job_id AAD MUST fail
        assert_eq!(
            decrypt_response_as_user(&user, 12, 7, &resp_parsed),
            Err(CryptoError::AuthenticationFailed)
        );
    }
}
