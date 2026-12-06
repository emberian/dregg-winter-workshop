//! A real `DRGDEL02` bundle: an ES256 signature by a freshly built software authenticator over a
//! WebAuthn-shaped assertion of the channel-scoped delegation challenge, proved by `panzk-passkey`.
#![allow(dead_code)]

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine;
use p256::ecdsa::{signature::hazmat::PrehashSigner, Signature, SigningKey};
use panzk_passkey::delegation::{
    blinded_key_commitment, channel_key_commitment, delegation_challenge, es256_cose_key,
    ChannelDelegationScope, DelegationBundle, DEFAULT_STATEMENT_BASE,
};
use panzk_passkey::statement::{Assertion, Statement};
use panzk_passkey::zk_passkey::{PasskeyProfile, ZkPasskeySystem};
use sha2::{Digest, Sha256};

pub const RP_ID: &str = "dregg.example";
pub const ORIGIN: &str = "https://dregg.example";

pub struct Credential {
    key: SigningKey,
    qx: [u8; 32],
    qy: [u8; 32],
    cose: Vec<u8>,
    default_blind: [u8; 32],
}

impl Credential {
    pub fn new(seed: u8) -> Self {
        let key = SigningKey::from_slice(&[seed; 32]).unwrap();
        let point = key.verifying_key().to_encoded_point(false);
        let xy = &point.as_bytes()[1..];
        let qx: [u8; 32] = xy[..32].try_into().unwrap();
        let qy: [u8; 32] = xy[32..].try_into().unwrap();
        let cose = es256_cose_key(&qx, &qy).to_vec();
        Self { key, qx, qy, cose, default_blind: [seed ^ 0x5a; 32] }
    }

    pub fn commitment(&self) -> [u8; 32] {
        blinded_key_commitment(&self.qx, &self.qy, &self.default_blind)
    }

    /// Derive a per-channel unlinkable `(commitment_blind, key_commitment)` from `salt`.
    pub fn channel_commitment(
        &self,
        salt: &[u8; 32],
        pk_chan: &[u8; 32],
        epoch: u64,
        scope: &ChannelDelegationScope,
    ) -> ([u8; 32], [u8; 32]) {
        channel_key_commitment(&self.qx, &self.qy, salt, pk_chan, epoch, scope)
    }

    /// One user-verified tap delegating `(pk_chan, epoch, scope)` under a specific 32-byte `blind`.
    pub fn delegate_with_blind(
        &self,
        pk_chan: [u8; 32],
        epoch: u64,
        scope: ChannelDelegationScope,
        blind: [u8; 32],
    ) -> DelegationBundle {
        let key_commitment = blinded_key_commitment(&self.qx, &self.qy, &blind);
        let challenge = delegation_challenge(&pk_chan, epoch, &scope);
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
            key_commitment,
            cdj_len: cdj.len(),
        };
        let assertion = Assertion {
            auth_data,
            client_data_json: cdj.clone(),
            cose_key: self.cose.clone(),
            blind,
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
            key_commitment,
            require_uv: true,
            stored_sign_count: 0,
            cdj_len: cdj.len(),
            pk_chan,
            epoch,
            scope,
            proof,
            voucher: None,
        }
    }

    /// One user-verified tap delegating `(pk_chan, epoch, scope)` with the credential's default blind.
    pub fn delegate(
        &self,
        pk_chan: [u8; 32],
        epoch: u64,
        scope: ChannelDelegationScope,
    ) -> DelegationBundle {
        self.delegate_with_blind(pk_chan, epoch, scope, self.default_blind)
    }

    /// One user-verified tap with a freshly derived unlinkable per-channel blind.
    pub fn delegate_unlinkable(
        &self,
        pk_chan: [u8; 32],
        epoch: u64,
        scope: ChannelDelegationScope,
        salt: [u8; 32],
    ) -> DelegationBundle {
        let (blind, _) = self.channel_commitment(&salt, &pk_chan, epoch, &scope);
        self.delegate_with_blind(pk_chan, epoch, scope, blind)
    }
}
