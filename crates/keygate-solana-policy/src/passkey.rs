//! Owner delegation of a channel key by one WebAuthn tap.
//!
//! The owner's authenticator signs a challenge that commits to the channel key and an epoch:
//!
//! ```text
//! challenge = SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan (32) || epoch (u64 LE))
//! ```
//!
//! The authenticator returns `authenticatorData`, `clientDataJSON` and an ECDSA P-256 / SHA-256
//! signature (ASN.1 DER) over `authenticatorData || SHA-256(clientDataJSON)`. This module checks
//! that assertion against an [`PasskeyOwnerPin`], the credential the owner pinned beforehand:
//!
//! * the signature verifies under the pinned credential public key;
//! * `rpIdHash` is the pinned relying party's, and the user-present and user-verified flags are set;
//! * `clientDataJSON` is a `webauthn.get` for the pinned origin, not cross-origin, whose
//!   `challenge` is exactly the base64url of the delegation challenge for `(pk_chan, epoch)`.
//!
//! The assertion commits to the key and the epoch only. Spend limits are not in it; they are the
//! pin's [`PasskeyCeilings`], which the broker holds the enrolled channel under.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use ring::digest;
use ring::signature;
use serde::Deserialize;
use thiserror::Error;

/// Domain of the delegation challenge, shared with the passkey client.
pub const DELEGATE_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v1";
const MAX_AUTHENTICATOR_DATA: usize = 1024;
const MAX_CLIENT_DATA_JSON: usize = 4096;
const FLAG_USER_PRESENT: u8 = 0x01;
const FLAG_USER_VERIFIED: u8 = 0x04;

/// `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan || epoch_le8)`.
pub fn delegation_challenge(pk_chan: &[u8; 32], epoch: u64) -> [u8; 32] {
    let mut ctx = digest::Context::new(&digest::SHA256);
    ctx.update(DELEGATE_DOMAIN);
    ctx.update(pk_chan);
    ctx.update(&epoch.to_le_bytes());
    ctx.finish().as_ref().try_into().expect("SHA-256 is 32 bytes")
}

/// Ceilings an enrolled channel may not exceed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PasskeyCeilings {
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub max_window_secs: u64,
    pub window_fee_cap: u64,
}

/// The owner's pinned credential and the relying party it signs for.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyOwnerPin {
    /// Uncompressed SEC1 P-256 point, `0x04 || x || y`.
    pub credential_pubkey: [u8; 65],
    /// `SHA-256(rp_id)`.
    pub rp_id_hash: [u8; 32],
    /// The exact `origin` string `clientDataJSON` must carry.
    pub origin: String,
    pub ceilings: PasskeyCeilings,
}

impl PasskeyOwnerPin {
    /// Stable identifier of the pinned credential: `SHA-256(credential_pubkey)`.
    pub fn id(&self) -> [u8; 32] {
        digest::digest(&digest::SHA256, &self.credential_pubkey)
            .as_ref()
            .try_into()
            .expect("SHA-256 is 32 bytes")
    }
}

/// One WebAuthn assertion.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PasskeyAssertion {
    pub authenticator_data: Vec<u8>,
    pub client_data_json: Vec<u8>,
    /// ASN.1 DER ECDSA signature.
    pub signature: Vec<u8>,
}

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum PasskeyError {
    #[error("assertion field exceeds its size limit")]
    PayloadTooLarge,
    #[error("authenticatorData is shorter than 37 bytes")]
    MalformedAuthenticatorData,
    #[error("rpIdHash is not the pinned relying party's")]
    RpIdMismatch,
    #[error("the user-present flag is not set")]
    UserPresenceMissing,
    #[error("the user-verified flag is not set")]
    UserVerificationMissing,
    #[error("clientDataJSON is not a well-formed client data object")]
    MalformedClientData,
    #[error("clientDataJSON type is not webauthn.get")]
    WrongClientDataType,
    #[error("clientDataJSON challenge is not the delegation challenge for this key and epoch")]
    ChallengeMismatch,
    #[error("clientDataJSON origin is not the pinned origin")]
    OriginMismatch,
    #[error("the assertion was made cross-origin")]
    CrossOrigin,
    #[error("the assertion signature does not verify under the pinned credential")]
    BadSignature,
}

#[derive(Deserialize)]
struct ClientData<'a> {
    #[serde(rename = "type")]
    kind: &'a str,
    challenge: &'a str,
    origin: &'a str,
    #[serde(rename = "crossOrigin", default)]
    cross_origin: Option<bool>,
}

/// Verify that the pinned owner passkey delegated `pk_chan` at `epoch`.
pub fn verify_passkey_delegation(
    pin: &PasskeyOwnerPin,
    pk_chan: &[u8; 32],
    epoch: u64,
    a: &PasskeyAssertion,
) -> Result<(), PasskeyError> {
    if a.authenticator_data.len() > MAX_AUTHENTICATOR_DATA || a.client_data_json.len() > MAX_CLIENT_DATA_JSON {
        return Err(PasskeyError::PayloadTooLarge);
    }
    let auth = &a.authenticator_data;
    if auth.len() < 37 {
        return Err(PasskeyError::MalformedAuthenticatorData);
    }
    if auth[..32] != pin.rp_id_hash {
        return Err(PasskeyError::RpIdMismatch);
    }
    if auth[32] & FLAG_USER_PRESENT == 0 {
        return Err(PasskeyError::UserPresenceMissing);
    }
    if auth[32] & FLAG_USER_VERIFIED == 0 {
        return Err(PasskeyError::UserVerificationMissing);
    }
    let cd: ClientData<'_> =
        serde_json::from_slice(&a.client_data_json).map_err(|_| PasskeyError::MalformedClientData)?;
    if cd.kind != "webauthn.get" {
        return Err(PasskeyError::WrongClientDataType);
    }
    let want = URL_SAFE_NO_PAD.encode(delegation_challenge(pk_chan, epoch));
    if cd.challenge != want {
        return Err(PasskeyError::ChallengeMismatch);
    }
    if cd.origin != pin.origin {
        return Err(PasskeyError::OriginMismatch);
    }
    if cd.cross_origin == Some(true) {
        return Err(PasskeyError::CrossOrigin);
    }
    let mut signed = auth.clone();
    signed.extend_from_slice(digest::digest(&digest::SHA256, &a.client_data_json).as_ref());
    signature::UnparsedPublicKey::new(&signature::ECDSA_P256_SHA256_ASN1, &pin.credential_pubkey)
        .verify(&signed, &a.signature)
        .map_err(|_| PasskeyError::BadSignature)
}

/// A software authenticator for tests: signs as a WebAuthn platform authenticator does.
#[doc(hidden)]
pub mod testing {
    use super::*;
    use ring::rand::SystemRandom;
    use ring::signature::{EcdsaKeyPair, KeyPair, ECDSA_P256_SHA256_ASN1_SIGNING};

    pub const RP_ID: &str = "keys.example.test";
    pub const ORIGIN: &str = "https://keys.example.test";

    pub struct SoftPasskey {
        key: EcdsaKeyPair,
    }

    impl SoftPasskey {
        pub fn generate() -> Self {
            let rng = SystemRandom::new();
            let pkcs8 = EcdsaKeyPair::generate_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, &rng).unwrap();
            Self { key: EcdsaKeyPair::from_pkcs8(&ECDSA_P256_SHA256_ASN1_SIGNING, pkcs8.as_ref(), &rng).unwrap() }
        }

        pub fn pin(&self, ceilings: PasskeyCeilings) -> PasskeyOwnerPin {
            PasskeyOwnerPin {
                credential_pubkey: self.key.public_key().as_ref().try_into().unwrap(),
                rp_id_hash: digest::digest(&digest::SHA256, RP_ID.as_bytes()).as_ref().try_into().unwrap(),
                origin: ORIGIN.into(),
                ceilings,
            }
        }

        /// An assertion over `challenge` with the given authenticator flags and client data.
        pub fn assert_raw(&self, rp_id: &str, flags: u8, client_data_json: Vec<u8>) -> PasskeyAssertion {
            let mut auth = digest::digest(&digest::SHA256, rp_id.as_bytes()).as_ref().to_vec();
            auth.push(flags);
            auth.extend_from_slice(&1u32.to_be_bytes());
            let mut signed = auth.clone();
            signed.extend_from_slice(digest::digest(&digest::SHA256, &client_data_json).as_ref());
            let sig = self.key.sign(&SystemRandom::new(), &signed).unwrap();
            PasskeyAssertion { authenticator_data: auth, client_data_json, signature: sig.as_ref().to_vec() }
        }

        pub fn client_data(kind: &str, challenge: &[u8; 32], origin: &str) -> Vec<u8> {
            format!(
                r#"{{"type":"{kind}","challenge":"{}","origin":"{origin}","crossOrigin":false}}"#,
                URL_SAFE_NO_PAD.encode(challenge)
            )
            .into_bytes()
        }

        /// The assertion the owner's one tap produces for `(pk_chan, epoch)`.
        pub fn delegate(&self, pk_chan: &[u8; 32], epoch: u64) -> PasskeyAssertion {
            let cd = Self::client_data("webauthn.get", &delegation_challenge(pk_chan, epoch), ORIGIN);
            self.assert_raw(RP_ID, FLAG_USER_PRESENT | FLAG_USER_VERIFIED, cd)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::testing::*;
    use super::*;

    const CEIL: PasskeyCeilings =
        PasskeyCeilings { deposit_cap: 1_000_000, max_fee_per_prompt: 100, max_window_secs: 3_600, window_fee_cap: 500 };

    #[test]
    fn challenge_matches_the_passkey_client_vector() {
        // SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || [0x11; 32] || 7u64 LE), as panzk computes it.
        assert_eq!(
            delegation_challenge(&[0x11; 32], 7).iter().map(|b| format!("{b:02x}")).collect::<String>(),
            "ec07b1e3f2d6043a667c9daabf391b5aed65a19bbb955d361d7a14a6337a3c57"
        );
    }

    #[test]
    fn the_owners_tap_verifies_and_every_binding_is_enforced() {
        let pk = SoftPasskey::generate();
        let pin = pk.pin(CEIL);
        let chan = [0x42; 32];
        let ok = pk.delegate(&chan, 3);
        verify_passkey_delegation(&pin, &chan, 3, &ok).unwrap();

        // A different epoch or channel key is a different challenge.
        assert_eq!(verify_passkey_delegation(&pin, &chan, 4, &ok), Err(PasskeyError::ChallengeMismatch));
        assert_eq!(verify_passkey_delegation(&pin, &[0x43; 32], 3, &ok), Err(PasskeyError::ChallengeMismatch));

        // Another credential's signature.
        let other = SoftPasskey::generate().delegate(&chan, 3);
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &other), Err(PasskeyError::BadSignature));

        // Tampered authenticator data or client data breaks the signature.
        let mut t = ok.clone();
        t.authenticator_data[36] ^= 1;
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &t), Err(PasskeyError::BadSignature));
        let mut t = ok.clone();
        t.client_data_json.push(b' ');
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &t), Err(PasskeyError::BadSignature));
        let mut t = ok.clone();
        let n = t.signature.len();
        t.signature[n - 1] ^= 1;
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &t), Err(PasskeyError::BadSignature));

        let ch = delegation_challenge(&chan, 3);
        let up_uv = FLAG_USER_PRESENT | FLAG_USER_VERIFIED;
        let cd = |kind, origin| SoftPasskey::client_data(kind, &ch, origin);
        let cases: [(PasskeyAssertion, PasskeyError); 6] = [
            (pk.assert_raw("evil.example", up_uv, cd("webauthn.get", ORIGIN)), PasskeyError::RpIdMismatch),
            (pk.assert_raw(RP_ID, FLAG_USER_VERIFIED, cd("webauthn.get", ORIGIN)), PasskeyError::UserPresenceMissing),
            (pk.assert_raw(RP_ID, FLAG_USER_PRESENT, cd("webauthn.get", ORIGIN)), PasskeyError::UserVerificationMissing),
            (pk.assert_raw(RP_ID, up_uv, cd("webauthn.create", ORIGIN)), PasskeyError::WrongClientDataType),
            (pk.assert_raw(RP_ID, up_uv, cd("webauthn.get", "https://evil.example")), PasskeyError::OriginMismatch),
            (pk.assert_raw(RP_ID, up_uv, b"not json".to_vec()), PasskeyError::MalformedClientData),
        ];
        for (a, want) in cases {
            assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &a), Err(want));
        }
        let cross = format!(
            r#"{{"type":"webauthn.get","challenge":"{}","origin":"{ORIGIN}","crossOrigin":true}}"#,
            URL_SAFE_NO_PAD.encode(ch)
        );
        assert_eq!(
            verify_passkey_delegation(&pin, &chan, 3, &pk.assert_raw(RP_ID, up_uv, cross.into_bytes())),
            Err(PasskeyError::CrossOrigin)
        );
        let short = PasskeyAssertion { authenticator_data: vec![0; 36], ..ok.clone() };
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &short), Err(PasskeyError::MalformedAuthenticatorData));
        let big = PasskeyAssertion { client_data_json: vec![b' '; 5000], ..ok };
        assert_eq!(verify_passkey_delegation(&pin, &chan, 3, &big), Err(PasskeyError::PayloadTooLarge));
    }
}
