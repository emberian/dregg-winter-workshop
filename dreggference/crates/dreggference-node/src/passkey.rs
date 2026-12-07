// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Passkey-delegated channel keys: a worker that pins a WebAuthn credential commitment serves only
//! channel keys that a `DRGDEL02` bundle (`panzk-passkey`) delegates from that credential.
//!
//! The bundle is a zero-knowledge proof of an ES256 assertion over
//! `SHA-256("DRGCHN/PASSKEY-DELEGATE/v2" || pk_chan || epoch || channel_id || spend_cap || expiry_epoch)`;
//! the vouchers it authorizes are the ordinary `127`-byte `DRGCHN/STATE/v1` signatures under
//! `pk_chan`. Each worker/channel may pin an unlinkable channel-salted `key_commitment` so two
//! workers cannot correlate the same hardware passkey.

use std::collections::BTreeSet;
use std::sync::Mutex;

use ed25519_dalek::{Signature, VerifyingKey};
use panzk_passkey::delegation::DelegationBundle;
use panzk_passkey::zk_passkey::PasskeyProfile;

/// Decides whether a presented delegation bundle authorizes a channel key.
pub trait DelegationPolicy: Send + Sync {
    /// Returns the delegated channel public key, or why the bundle is refused.
    fn authorize(&self, bundle: &[u8]) -> Result<[u8; 32], String>;
    /// Whether this channel key is currently delegated.
    fn admits(&self, pk_chan: &[u8; 32]) -> bool;
}

/// What the worker pins about the credential.
#[derive(Clone, Debug)]
pub struct PasskeyPin {
    pub key_commitment: [u8; 32],
    pub rp_id: Vec<u8>,
    pub origin: String,
    pub require_uv: bool,
    pub min_epoch: u64,
}

/// The channel keys of the newest epoch presented so far. A bundle of a newer epoch revokes the
/// keys of every older one.
pub struct PinnedPasskey {
    pin: PasskeyPin,
    current: Mutex<(u64, BTreeSet<[u8; 32]>)>,
}

impl PinnedPasskey {
    pub fn new(pin: PasskeyPin) -> Self {
        let floor = pin.min_epoch;
        Self { pin, current: Mutex::new((floor, BTreeSet::new())) }
    }
}

/// Verify a `DRGDEL02` bundle against the pin: credential, relying party, origin, user
/// verification, channel scope validity, the shipping proof profiles, the proof itself and any
/// attached voucher.
pub fn verify_delegation(pin: &PasskeyPin, raw: &[u8]) -> Result<DelegationBundle, String> {
    let bundle = DelegationBundle::from_bytes(raw).map_err(|e| format!("DRGDEL02: {e:?}"))?;
    if bundle.key_commitment != pin.key_commitment {
        return Err("delegation is from another passkey".into());
    }
    if bundle.rp_id != pin.rp_id || bundle.origin != pin.origin {
        return Err("delegation is for another relying party or origin".into());
    }
    if pin.require_uv && !bundle.require_uv {
        return Err("delegation does not prove user verification".into());
    }
    if !matches!(bundle.profile, PasskeyProfile::Everyday80 | PasskeyProfile::Standard128) {
        return Err("unknown proof profile".into());
    }
    if bundle.epoch < pin.min_epoch {
        return Err(format!("delegation epoch {} is below the floor {}", bundle.epoch, pin.min_epoch));
    }
    bundle
        .scope
        .validate(bundle.epoch)
        .map_err(|e| format!("delegation scope rejected: {e:?}"))?;
    bundle
        .verify_with(|pk, msg, sig| {
            VerifyingKey::from_bytes(pk)
                .is_ok_and(|k| k.verify_strict(msg, &Signature::from_bytes(sig)).is_ok())
        })
        .map_err(|e| format!("delegation proof rejected: {e:?}"))?;
    Ok(bundle)
}

impl DelegationPolicy for PinnedPasskey {
    fn authorize(&self, raw: &[u8]) -> Result<[u8; 32], String> {
        let bundle = verify_delegation(&self.pin, raw)?;
        let mut current = self.current.lock().map_err(|_| "delegation table poisoned")?;
        if bundle.epoch < current.0 {
            return Err(format!("delegation epoch {} was superseded by {}", bundle.epoch, current.0));
        }
        if bundle.epoch > current.0 {
            *current = (bundle.epoch, BTreeSet::new());
        }
        if current.1.len() >= 64 {
            return Err("too many channel keys in this epoch".into());
        }
        current.1.insert(bundle.pk_chan);
        Ok(bundle.pk_chan)
    }

    fn admits(&self, pk: &[u8; 32]) -> bool {
        self.current.lock().is_ok_and(|c| c.1.contains(pk))
    }
}
