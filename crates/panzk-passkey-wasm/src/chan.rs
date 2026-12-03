//! Session keys derived from one WebAuthn `prf` output: a `DRGCHN01` channel-state signer and an
//! AES-256-GCM memory vault, all inside the module's linear memory.
//!
//! The 32-byte `prf` secret is the output of the authenticator's `hmac-secret` extension for a
//! fixed salt. It is deterministic for a credential, so a passkey synced through a keychain
//! yields the same bytes on every device, and nothing derived from it leaves the device.
//!
//! * `vault_key = HKDF-SHA256(prf, "DRGCHN/VAULT/v1")` seals the persistent memory vault.
//! * The channel signing key is generated for an epoch *before* the tap, because its public key
//!   goes into the tap's own challenge (`delegation_challenge`); a key derived from the same tap's
//!   `prf` could not be. After the tap it is wrapped under
//!   `HKDF-SHA256(prf, "DRGCHN/CHANWRAP/v1")` so a later tap on any device that holds the
//!   wrapped blob recovers it.
//! * `DRGCHN/STATE/v1` states are signed exactly as the program and `dreggference-node` expect:
//!   `15 B domain || channel (32) || seq (8) || cum_fee (8) || mmr_root (32) || receipt_leaf (32)`.

use aes_gcm::aead::{Aead, KeyInit, Payload};
use aes_gcm::{Aes256Gcm, Nonce};
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

pub const STATE_DOMAIN: &[u8; 15] = b"DRGCHN/STATE/v1";
pub const STATE_MESSAGE_LEN: usize = 15 + 32 + 80;
pub const DELEGATE_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v1";
pub const VAULT_INFO: &[u8] = b"DRGCHN/VAULT/v1";
pub const WRAP_INFO: &[u8] = b"DRGCHN/CHANWRAP/v1";
const VAULT_BLOB_MIN: usize = 12 + 16;

fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k = [0u8; 64];
    if key.len() > 64 {
        k[..32].copy_from_slice(&sha256(key));
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut inner = k.map(|b| b ^ 0x36).to_vec();
    inner.extend_from_slice(msg);
    let mut outer = k.map(|b| b ^ 0x5c).to_vec();
    outer.extend_from_slice(&sha256(&inner));
    sha256(&outer)
}

/// HKDF-SHA256 (RFC 5869) with one output block of 32 bytes.
pub fn hkdf32(salt: &[u8], ikm: &[u8], info: &[u8]) -> [u8; 32] {
    let prk = hmac_sha256(salt, ikm);
    let mut t = info.to_vec();
    t.push(1);
    hmac_sha256(&prk, &t)
}

/// `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan || epoch_le8)`: the WebAuthn challenge a
/// passkey signs to delegate `pk_chan` for `epoch`.
pub fn delegation_challenge(pk_chan: &[u8; 32], epoch: u64) -> [u8; 32] {
    let mut m = DELEGATE_DOMAIN.to_vec();
    m.extend_from_slice(pk_chan);
    m.extend_from_slice(&epoch.to_le_bytes());
    sha256(&m)
}

/// The 127-byte message both channel parties sign.
pub fn state_message(
    channel: &[u8; 32],
    seq: u64,
    cum_fee: u64,
    mmr_root: &[u8; 32],
    receipt_leaf: &[u8; 32],
) -> [u8; STATE_MESSAGE_LEN] {
    let mut out = [0u8; STATE_MESSAGE_LEN];
    out[..15].copy_from_slice(STATE_DOMAIN);
    out[15..47].copy_from_slice(channel);
    out[47..55].copy_from_slice(&seq.to_le_bytes());
    out[55..63].copy_from_slice(&cum_fee.to_le_bytes());
    out[63..95].copy_from_slice(mmr_root);
    out[95..].copy_from_slice(receipt_leaf);
    out
}

/// One open session.
pub struct Session {
    pub epoch: u64,
    key: SigningKey,
    vault_key: Option<[u8; 32]>,
}

impl Session {
    /// A fresh epoch key from 32 bytes of host randomness.
    pub fn new(epoch: u64, seed: [u8; 32]) -> Self {
        Self { epoch, key: SigningKey::from_bytes(&seed), vault_key: None }
    }

    pub fn public(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    pub fn challenge(&self) -> [u8; 32] {
        delegation_challenge(&self.public(), self.epoch)
    }

    /// Derive the vault key from the tap's `prf` output and wrap the channel key for later taps.
    /// Returns `nonce (12) || ciphertext (32) || tag (16)`.
    pub fn open(&mut self, prf: &[u8; 32], nonce: [u8; 12]) -> Vec<u8> {
        self.vault_key = Some(hkdf32(b"", prf, VAULT_INFO));
        let wrap = hkdf32(b"", prf, WRAP_INFO);
        let aad = self.wrap_aad();
        seal(&wrap, nonce, &aad, &self.key.to_bytes())
    }

    fn wrap_aad(&self) -> Vec<u8> {
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&self.epoch.to_le_bytes());
        aad.extend_from_slice(&self.public());
        aad
    }

    /// Recover a session from a wrapped key. `pk_chan` and `epoch` are authenticated.
    pub fn restore(prf: &[u8; 32], epoch: u64, pk_chan: &[u8; 32], wrapped: &[u8]) -> Option<Self> {
        let wrap = hkdf32(b"", prf, WRAP_INFO);
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&epoch.to_le_bytes());
        aad.extend_from_slice(pk_chan);
        let sk: [u8; 32] = open(&wrap, &aad, wrapped)?.try_into().ok()?;
        let key = SigningKey::from_bytes(&sk);
        (key.verifying_key().to_bytes() == *pk_chan)
            .then(|| Self { epoch, key, vault_key: Some(hkdf32(b"", prf, VAULT_INFO)) })
    }

    /// Sign a channel state; returns the message and the signature.
    pub fn sign_state(
        &self,
        channel: &[u8; 32],
        seq: u64,
        cum_fee: u64,
        mmr_root: &[u8; 32],
        receipt_leaf: &[u8; 32],
    ) -> ([u8; STATE_MESSAGE_LEN], [u8; 64]) {
        let msg = state_message(channel, seq, cum_fee, mmr_root, receipt_leaf);
        (msg, self.key.sign(&msg).to_bytes())
    }

    pub fn vault_seal(&self, nonce: [u8; 12], aad: &[u8], plaintext: &[u8]) -> Option<Vec<u8>> {
        Some(seal(self.vault_key.as_ref()?, nonce, aad, plaintext))
    }

    pub fn vault_open(&self, aad: &[u8], blob: &[u8]) -> Option<Vec<u8>> {
        open(self.vault_key.as_ref()?, aad, blob)
    }
}

/// `nonce (12) || ciphertext || tag (16)`.
fn seal(key: &[u8; 32], nonce: [u8; 12], aad: &[u8], pt: &[u8]) -> Vec<u8> {
    let c = Aes256Gcm::new(key.into());
    let ct = c.encrypt(Nonce::from_slice(&nonce), Payload { msg: pt, aad }).expect("AES-GCM encrypt");
    let mut out = nonce.to_vec();
    out.extend_from_slice(&ct);
    out
}

fn open(key: &[u8; 32], aad: &[u8], blob: &[u8]) -> Option<Vec<u8>> {
    if blob.len() < VAULT_BLOB_MIN {
        return None;
    }
    let (nonce, ct) = blob.split_at(12);
    Aes256Gcm::new(key.into()).decrypt(Nonce::from_slice(nonce), Payload { msg: ct, aad }).ok()
}

pub fn verify_state(pk: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
    VerifyingKey::from_bytes(pk).is_ok_and(|k| k.verify_strict(msg, &Signature::from_bytes(sig)).is_ok())
}
