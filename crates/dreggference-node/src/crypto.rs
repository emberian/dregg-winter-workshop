// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Authenticated owner response encryption and custody transport key conversion.

use curve25519_dalek::constants::X25519_BASEPOINT;
use curve25519_dalek::edwards::CompressedEdwardsY;
use curve25519_dalek::montgomery::MontgomeryPoint;
use dreggference_wire::keccak::TurboShake256;
use ed25519_dalek::SigningKey;
use sha2::{Digest, Sha512};
use solana_keypair::Keypair;
use thiserror::Error;

pub const RESPONSE_ENVELOPE_MAGIC: [u8; 4] = *b"DFRS";
pub const ENVELOPE_VERSION: u8 = 2;
pub const RESPONSE_ENVELOPE_OVERHEAD: usize = 4 + 1 + 32 + 16; // 53 bytes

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
    #[error("ciphertext authentication tag mismatch")]
    AuthenticationFailed,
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
    program: &[u8; 32],
    job_id: u64,
    model_id: u64,
    user_pk: &[u8; 32],
    ephem_pk: &[u8; 32],
    shared: &[u8; 32],
    len: usize,
) -> (Vec<u8>, [u8; 32]){
    let mut xof = TurboShake256::new(DS_RESPONSE_KDF);
    xof.absorb(b"dreggference/response-kdf/v2")
        .absorb(program)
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
    program: &[u8; 32],
    mac_key: &[u8; 32],
    job_id: u64,
    model_id: u64,
    user_pk: &[u8; 32],
    ephem_pk: &[u8; 32],
    ciphertext: &[u8],
) -> [u8; 16]{
    let mut h = TurboShake256::new(DS_RESPONSE_AEAD);
    h.absorb(b"dreggference/response-aead/v2")
        .absorb(program)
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
    program: &[u8; 32],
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
        program,
        job_id,
        model_id,
        user_pk,
        &ephem_pk,
        &shared,
        plaintext.len(),
    );
    let ciphertext: Vec<u8> = plaintext.iter().zip(&pad).map(|(p, k)| p ^ k).collect();
    let tag = compute_response_tag(
        program,
        &mac_key,
        job_id,
        model_id,
        user_pk,
        &ephem_pk,
        &ciphertext,
    );
    Ok(ResponseCiphertext {
        ephem_pk,
        tag,
        ciphertext,
    })
}

/// Decrypt and authenticate a [`ResponseCiphertext`] using the user's Solana [`Keypair`].
pub fn decrypt_response_as_user(
    program: &[u8; 32],
    user_kp: &Keypair,
    job_id: u64,
    model_id: u64,
    envelope: &ResponseCiphertext,
) -> Result<Vec<u8>, CryptoError> {
    let user_pk: [u8; 32] = user_kp.to_bytes()[32..64].try_into().unwrap();
    let sk = keypair_to_x25519_secret(user_kp);
    let shared = x25519_ecdh(sk, &MontgomeryPoint(envelope.ephem_pk))?;
    let (pad, mac_key) = derive_response_stream(
        program,
        job_id,
        model_id,
        &user_pk,
        &envelope.ephem_pk,
        &shared,
        envelope.ciphertext.len(),
    );
    let expected = compute_response_tag(
        program,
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
    fn roundtrip_response_crypto() {
        let user = Keypair::new();
        // Response encryption & decryption
        let user_pk: [u8; 32] = user.to_bytes()[32..64].try_into().unwrap();
        let completion = b"Encrypted confidential completion: risk is within bounds.";
        let resp_env =
            encrypt_response_for_user(&[1; 32], &user_pk, 11, 7, completion, [0x77; 32]).unwrap();
        let resp_wire = resp_env.to_bytes();
        let resp_parsed = ResponseCiphertext::from_bytes(&resp_wire).unwrap();

        let dec = decrypt_response_as_user(&[1; 32], &user, 11, 7, &resp_parsed).unwrap();
        assert_eq!(dec, completion);

        // Wrong user key MUST fail
        let wrong_user = Keypair::new();
        assert_eq!(
            decrypt_response_as_user(&[1; 32], &wrong_user, 11, 7, &resp_parsed),
            Err(CryptoError::AuthenticationFailed)
        );

        // Wrong job_id AAD MUST fail
        assert_eq!(
            decrypt_response_as_user(&[1; 32], &user, 12, 7, &resp_parsed),
            Err(CryptoError::AuthenticationFailed)
        );
    }
}
