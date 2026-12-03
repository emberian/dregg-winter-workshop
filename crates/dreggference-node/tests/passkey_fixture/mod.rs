//! A real `DRGDEL01` bundle: an ES256 signature by a freshly built software authenticator over a
//! WebAuthn-shaped assertion of the delegation challenge, proved by `panzk-passkey`.
#![allow(dead_code)]

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use p256::ecdsa::{signature::hazmat::PrehashSigner, Signature, SigningKey};
use panzk_passkey::delegation::{delegation_challenge, DelegationBundle, DEFAULT_STATEMENT_BASE};
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem};
use sha2::{Digest, Sha256};

pub const RP_ID: &str = "dregg.example";
pub const ORIGIN: &str = "https://dregg.example";

pub struct Credential {
    key: SigningKey,
    cose: Vec<u8>,
    blind: [u8; 32],
}

impl Credential {
    pub fn new(seed: u8) -> Self {
        let key = SigningKey::from_slice(&[seed; 32]).unwrap();
        let point = key.verifying_key().to_encoded_point(false);
        let xy = &point.as_bytes()[1..];
        let mut cose = vec![0xA5, 0x01, 0x02, 0x03, 0x26, 0x20, 0x01, 0x21, 0x58, 0x20];
        cose.extend_from_slice(&xy[..32]);
        cose.extend_from_slice(&[0x22, 0x58, 0x20]);
        cose.extend_from_slice(&xy[32..]);
        Self { key, cose, blind: [seed ^ 0x5a; 32] }
    }

    pub fn commitment(&self) -> [u8; 32] {
        Sha256::digest([self.cose.as_slice(), &self.blind].concat()).into()
    }

    /// One user-verified tap delegating `pk_chan` for `epoch`.
    pub fn delegate(&self, pk_chan: [u8; 32], epoch: u64) -> DelegationBundle {
        let challenge = delegation_challenge(&pk_chan, epoch);
        let cdj = format!(
            "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{ORIGIN}\",\"crossOrigin\":false}}",
            URL_SAFE_NO_PAD.encode(challenge)
        )
        .into_bytes();
        let mut auth_data = Sha256::digest(RP_ID).to_vec();
        auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
        let prehash = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
        let sig: Signature = self.key.sign_prehash(&prehash).unwrap();
        let rs = sig.to_bytes();
        let stmt = Statement {
            base: DEFAULT_STATEMENT_BASE,
            rp_id: RP_ID.as_bytes().to_vec(),
            challenge: challenge.to_vec(),
            origin: ORIGIN.into(),
            stored_sign_count: 0,
            require_uv: true,
            key_commitment: self.commitment(),
            cdj_len: cdj.len(),
        };
        let assertion = Assertion {
            auth_data,
            client_data_json: cdj.clone(),
            cose_key: self.cose.clone(),
            blind: self.blind,
            sig_r: rs[..32].try_into().unwrap(),
            sig_s: rs[32..].try_into().unwrap(),
        };
        let proof = ZkPasskeySystem::new(&stmt)
            .unwrap()
            .prove_spine_with_profile(&stmt, &assertion, PasskeyProfile::Everyday80, [3; 32])
            .unwrap();
        DelegationBundle {
            profile: PasskeyProfile::Everyday80,
            base: DEFAULT_STATEMENT_BASE,
            rp_id: RP_ID.as_bytes().to_vec(),
            origin: ORIGIN.into(),
            key_commitment: self.commitment(),
            require_uv: true,
            stored_sign_count: 0,
            cdj_len: cdj.len(),
            pk_chan,
            epoch,
            proof,
            voucher: None,
        }
    }
}
