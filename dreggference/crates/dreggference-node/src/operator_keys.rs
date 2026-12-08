// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Single-seed deterministic operator key derivation (`Ed25519` + `Ed448` + `X448` + `ML-DSA-44`).
//!
//! An operator setting up a worker on localnet or Solana Devnet only has to manage **one**
//! 32-byte master seed (such as a standard Solana JSON keypair file). All protocol keys are
//! derived deterministically with explicit FIPS 202 `SHAKE256` domain separation:
//!
//! 1. **Solana / `Ed25519` operator keypair**: `master_seed` (`32 B`) directly, so an existing
//!    Solana operator keypair file (`--keypair operator.json`) keeps its exact on-chain address.
//! 2. **`Ed448` node identity key (`57 B` seed)**:
//!    `SHAKE256("dreggference/operator-ed448-seed/v1" || master_seed, 57)`.
//! 3. **`X448` transport key (`56 B` seed)**:
//!    `SHAKE256("dreggference/operator-x448-seed/v1" || master_seed, 56)`.
//! 4. **Post-quantum identity root (`32 B`)**:
//!    `SHAKE256("dreggference/operator-pq-root/v1" || master_seed, 32)`.
//! 5. **`ML-DSA-44` receipt & fraud-statement key (`32 B` `xi`)**:
//!    `derive_mldsa44_seed("dreggference/mldsa44-seed/v1", ed448_seed)`, matching
//!    [`ReceiptPqKey::from_ed448`] and external `dark-pouw-worker --key-file <ed448_seed>` bit for
//!    bit.
//!
//! Because RFC 8032 `Ed25519` (`SHA-512`) and `Ed448` (`SHAKE256`) expand seeds into scalars via
//! one-way hashes, recovering a classical scalar from public keys does not expose `master_seed` or
//! `ed448_seed` and cannot derive the `ML-DSA-44` signing key.

use std::path::Path;

use dregg_id::ed448::{Ed448SigningKey, Ed448VerifyingKey, SECRET_KEY_LEN as ED448_SEED_LEN};
use dregg_id::node::OperatorId;
use dregg_id::x448::{X448Public, X448Secret, X448_LEN};
use dreggference_wire::mldsa44::{
    derive_mldsa44_seed, MLDSA44_PK_LEN, WORKER_MLDSA44_SEED_DOMAIN,
};
use dsig_field::keccak::shake256_parts;
use ed25519_dalek::{SigningKey as Ed25519SigningKey, VerifyingKey as Ed25519VerifyingKey};
use solana_address::Address;
use solana_keypair::Keypair;
use solana_signer::Signer;
use zeroize::Zeroizing;

use crate::chain::{load_keypair_file, ChainError};
use crate::receipt_pq::ReceiptPqKey;

/// FIPS 202 `SHAKE256` domain tag deriving the `57 B` `Ed448` seed from a `32 B` master seed.
pub const OPERATOR_ED448_SEED_DOMAIN: &[u8] = b"dreggference/operator-ed448-seed/v1";
/// FIPS 202 `SHAKE256` domain tag deriving the `56 B` `X448` seed from a `32 B` master seed.
pub const OPERATOR_X448_SEED_DOMAIN: &[u8] = b"dreggference/operator-x448-seed/v1";
/// FIPS 202 `SHAKE256` domain tag deriving the `32 B` `pq_root` from a `32 B` master seed.
pub const OPERATOR_PQ_ROOT_DOMAIN: &[u8] = b"dreggference/operator-pq-root/v1";

/// Deterministic operator key bundle derived from one `32 B` master seed / Solana keypair file.
pub struct OperatorKeys {
    pub solana_keypair: Keypair,
    pub ed25519: Ed25519SigningKey,
    pub ed448: Ed448SigningKey,
    pub x448: X448Secret,
    pub pq_root: [u8; 32],
    pub mldsa44: ReceiptPqKey,
}

impl OperatorKeys {
    /// Solana on-chain operator / `OperatorBond` owner address.
    pub fn operator_address(&self) -> Address {
        self.solana_keypair.pubkey()
    }

    /// Classical `Ed25519` verifying key matching [`Self::operator_address`].
    pub fn ed25519_verifying_key(&self) -> Ed25519VerifyingKey {
        self.ed25519.verifying_key()
    }

    /// `57 B` `Ed448` node identity verifying key registered in `OperatorNodeIdentity`.
    pub fn ed448_verifying_key(&self) -> Ed448VerifyingKey {
        self.ed448.verifying_key()
    }

    /// `56 B` `X448` transport public key registered in `OperatorNodeIdentity`.
    pub fn x448_public_key(&self) -> X448Public {
        self.x448.public_key()
    }

    /// Canonical `32 B` `OperatorId = BLAKE3("DRG-OP-ID-v1" || ed448_pk || pq_root)`.
    pub fn operator_id(&self) -> OperatorId {
        OperatorId::derive(&self.ed448.verifying_key(), &self.pq_root)
    }

    /// `1,312 B` FIPS 204 `ML-DSA-44` public verifying key.
    pub fn mldsa44_pk(&self) -> &[u8; MLDSA44_PK_LEN] {
        self.mldsa44.pk()
    }

    /// `SHA-256(mldsa44_pk)`, pinned on chain inside `OperatorNodeIdentity`.
    pub fn mldsa44_pk_hash(&self) -> [u8; 32] {
        self.mldsa44.pk_hash()
    }
}

/// Exact FIPS 202 `SHAKE256(domain || seed, N)` subkey derivation (zero heap allocation).
fn shake256_subkey<const N: usize>(domain: &[u8], seed: &[u8]) -> [u8; N] {
    let mut out = [0u8; N];
    shake256_parts(&[domain, seed], &mut out);
    out
}

/// Derive all operator cryptographic legs (`Ed25519`, `Ed448`, `X448`, `pq_root`, and `ML-DSA-44`)
/// deterministically from a single 32-byte master seed.
pub fn derive_operator_keys(master_seed: &[u8; 32]) -> OperatorKeys {
    let solana_keypair = Keypair::new_from_array(*master_seed);
    let ed25519 = Ed25519SigningKey::from_bytes(master_seed);

    let ed448_seed = Zeroizing::new(shake256_subkey::<ED448_SEED_LEN>(
        OPERATOR_ED448_SEED_DOMAIN,
        master_seed,
    ));
    let ed448 = Ed448SigningKey::from_seed(*ed448_seed);

    let x448_seed = Zeroizing::new(shake256_subkey::<X448_LEN>(
        OPERATOR_X448_SEED_DOMAIN,
        master_seed,
    ));
    let x448 = X448Secret::from_bytes(*x448_seed);

    let pq_root = shake256_subkey::<32>(OPERATOR_PQ_ROOT_DOMAIN, master_seed);

    let mldsa_xi = Zeroizing::new(derive_mldsa44_seed(
        WORKER_MLDSA44_SEED_DOMAIN,
        &*ed448_seed,
    ));
    let mldsa44 = ReceiptPqKey::from_xi(&mldsa_xi);

    OperatorKeys {
        solana_keypair,
        ed25519,
        ed448,
        x448,
        pq_root,
        mldsa44,
    }
}

/// Derive all operator keys from an in-memory Solana [`Keypair`].
pub fn derive_operator_keys_from_keypair(keypair: &Keypair) -> OperatorKeys {
    let raw = Zeroizing::new(keypair.to_bytes());
    let seed = Zeroizing::new(<[u8; 32]>::try_from(&raw[..32]).expect("32-byte Ed25519 seed"));
    derive_operator_keys(&seed)
}

/// Load a Solana JSON keypair file (64-byte array) or a 32-byte raw/hex master seed file and
/// derive the full [`OperatorKeys`] bundle from it.
pub fn derive_operator_keys_from_file(path: &Path) -> Result<OperatorKeys, ChainError> {
    if let Ok(kp) = load_keypair_file(path) {
        return Ok(derive_operator_keys_from_keypair(&kp));
    }
    let invalid_key = || {
        ChainError::Decode(format!(
            "{}: expected a 64-byte Solana keypair JSON file or a 32-byte raw/hex master seed",
            path.display()
        ))
    };
    let raw = Zeroizing::new(std::fs::read(path)?);
    if raw.len() == 32 {
        let seed_bytes = raw.get(..32).ok_or_else(|| invalid_key())?;
        let seed = Zeroizing::new(
            <[u8; 32]>::try_from(seed_bytes).map_err(|_| invalid_key())?,
        );
        return Ok(derive_operator_keys(&seed));
    }
    if let Ok(text) = std::str::from_utf8(&raw) {
        let clean = text.trim().strip_prefix("0x").unwrap_or(text.trim());
        if clean.len() == 64 {
            let mut seed = Zeroizing::new([0u8; 32]);
            let mut ok = true;
            for i in 0..32 {
                match u8::from_str_radix(&clean[2 * i..2 * i + 2], 16) {
                    Ok(b) => seed[i] = b,
                    Err(_) => {
                        ok = false;
                        break;
                    }
                }
            }
            if ok {
                return Ok(derive_operator_keys(&seed));
            }
        }
    }
    Err(invalid_key())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn derive_operator_keys_is_deterministic_domain_separated_and_mldsa44_aligned() {
        let seed_a = [0x42u8; 32];
        let seed_b = [0x43u8; 32];

        let k1 = derive_operator_keys(&seed_a);
        let k2 = derive_operator_keys(&seed_a);
        let k3 = derive_operator_keys(&seed_b);

        // 1. Solana address matches Ed25519 key and keypair round-trip.
        assert_eq!(k1.operator_address().as_array(), k1.ed25519_verifying_key().as_bytes());
        let from_kp = derive_operator_keys_from_keypair(&k1.solana_keypair);
        assert_eq!(k1.operator_address(), from_kp.operator_address());
        assert_eq!(k1.ed448_verifying_key(), from_kp.ed448_verifying_key());
        assert_eq!(k1.x448_public_key(), from_kp.x448_public_key());
        assert_eq!(k1.pq_root, from_kp.pq_root);
        assert_eq!(k1.mldsa44_pk_hash(), from_kp.mldsa44_pk_hash());

        // 2. Determinism across calls and sensitivity to master seed changes.
        assert_eq!(k1.ed448_verifying_key(), k2.ed448_verifying_key());
        assert_eq!(k1.mldsa44_pk_hash(), k2.mldsa44_pk_hash());
        assert_ne!(k1.operator_address(), k3.operator_address());
        assert_ne!(k1.ed448_verifying_key(), k3.ed448_verifying_key());
        assert_ne!(k1.x448_public_key(), k3.x448_public_key());
        assert_ne!(k1.pq_root, k3.pq_root);
        assert_ne!(k1.mldsa44_pk_hash(), k3.mldsa44_pk_hash());

        // 3. Domain separation: Ed448 seed, X448 seed, and pq_root are all distinct.
        assert_ne!(&k1.ed448.as_seed()[..32], &seed_a);
        assert_ne!(&k1.ed448.as_seed()[..56], k1.x448.as_bytes());
        assert_ne!(&k1.pq_root, &seed_a);

        // 4. Exact agreement with ReceiptPqKey::from_ed448 (and external workers loading ed448 seed).
        let from_ed448 = ReceiptPqKey::from_ed448(&k1.ed448);
        assert_eq!(k1.mldsa44_pk(), from_ed448.pk());
        assert_eq!(k1.mldsa44_pk_hash(), from_ed448.pk_hash());
        assert_ne!(k1.mldsa44_pk_hash(), [0u8; 32]);

        // 5. Cross-check SHAKE256 output against qsag_accel::keccak::Shake256 reference.
        let mut ref_xof = qsag_accel::keccak::Shake256::new();
        ref_xof.absorb(OPERATOR_ED448_SEED_DOMAIN);
        ref_xof.absorb(&seed_a);
        ref_xof.finalize(0x1f);
        let mut ref_ed448 = [0u8; ED448_SEED_LEN];
        ref_xof.squeeze(&mut ref_ed448);
        assert_eq!(k1.ed448.as_seed(), &ref_ed448);

        // 6. Receipt attestation under derived ML-DSA-44 key verifies cleanly.
        let att = k1.mldsa44.attest(&[0x9Au8; 32]);
        assert!(att.verify(&[0x9Au8; 32]));
    }

    #[test]
    fn derive_operator_keys_from_file_supports_solana_json_raw_and_hex() {
        let dir = tempfile::tempdir().unwrap();
        let seed = [0x7Bu8; 32];
        let expected = derive_operator_keys(&seed);

        let json_path = dir.path().join("operator.json");
        std::fs::write(
            &json_path,
            serde_json::to_vec(&expected.solana_keypair.to_bytes().to_vec()).unwrap(),
        )
        .unwrap();
        let from_json = derive_operator_keys_from_file(&json_path).unwrap();
        assert_eq!(from_json.operator_address(), expected.operator_address());
        assert_eq!(from_json.mldsa44_pk_hash(), expected.mldsa44_pk_hash());

        let raw_path = dir.path().join("master.seed");
        std::fs::write(&raw_path, seed).unwrap();
        let from_raw = derive_operator_keys_from_file(&raw_path).unwrap();
        assert_eq!(from_raw.mldsa44_pk_hash(), expected.mldsa44_pk_hash());

        let hex_path = dir.path().join("master.hex");
        let hex: String = seed.iter().map(|b| format!("{b:02x}")).collect();
        std::fs::write(&hex_path, format!("0x{hex}\n")).unwrap();
        let from_hex = derive_operator_keys_from_file(&hex_path).unwrap();
        assert_eq!(from_hex.mldsa44_pk_hash(), expected.mldsa44_pk_hash());

        let short_path = dir.path().join("short.seed");
        std::fs::write(&short_path, [0x7Bu8; 31]).unwrap();
        assert!(matches!(
            derive_operator_keys_from_file(&short_path),
            Err(ChainError::Decode(_))
        ));
    }
}
