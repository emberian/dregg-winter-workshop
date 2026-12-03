//! Passkey-to-`DRGCHN01` channel delegation wire codecs and verifier (`DRGDEL01`),
//! matching `PanZk.Passkey.Delegation` (`lean/PanZk/Passkey/Delegation.lean`).
//!
//! A [`DelegationBundle`] binds an off-chain Ed25519 channel key `pk_chan` for `epoch` to a
//! committed WebAuthn ES256 credential `key_commitment = SHA-256(COSE_Key || blind)` by verifying
//! [`ZkPasskeySystem`] on `challenge = SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan || epoch_le8)`,
//! optionally paired with a signed `127`-byte `DRGCHN/STATE/v1` channel state voucher under `pk_chan`.
//! Neither `credentialId` nor any `WebAuthn prf` secret appears in the bundle.

use dsig_realcrypto::sha256::sha256;

use crate::PasskeyError;
use crate::statement::Statement;
use crate::zk_passkey::{PasskeyProfile, ZkPasskeySystem, ZkSpinePasskeyProof};

/// Domain tag for passkey-to-channel delegation challenges (`26` bytes).
pub const DELEGATE_DOMAIN: &[u8] = b"DRGCHN/PASSKEY-DELEGATE/v1";

/// Domain tag for `127`-byte `DRGCHN01` co-signed channel states (`15` bytes).
pub const STATE_DOMAIN: &[u8; 15] = b"DRGCHN/STATE/v1";

/// Exact byte length of a `DRGCHN/STATE/v1` channel state message (`15 + 32 + 8 + 8 + 32 + 32`).
pub const STATE_MESSAGE_LEN: usize = 127;

/// Wire magic for a serialized [`DelegationBundle`] (`8` bytes).
pub const DELEGATION_BUNDLE_MAGIC: &[u8; 8] = b"DRGDEL01";

/// Current [`DelegationBundle`] wire format version.
pub const DELEGATION_BUNDLE_VERSION: u8 = 1;

/// Default memory base used by browser and node passkey statements (`1 MiB`).
pub const DEFAULT_STATEMENT_BASE: u64 = 1 << 20;

/// Compute `SHA-256("DRGCHN/PASSKEY-DELEGATE/v1" || pk_chan || epoch_le8)`, matching
/// `PanZk.Passkey.Delegation.delegationChallenge`.
pub fn delegation_challenge(pk_chan: &[u8; 32], epoch: u64) -> [u8; 32] {
    let mut pre = Vec::with_capacity(DELEGATE_DOMAIN.len() + 32 + 8);
    pre.extend_from_slice(DELEGATE_DOMAIN);
    pre.extend_from_slice(pk_chan);
    pre.extend_from_slice(&epoch.to_le_bytes());
    sha256(&pre)
}

/// Decoded payload of a `127`-byte `DRGCHN/STATE/v1` channel state voucher, byte-compatible with
/// `dreggference_wire::channel::ChannelState::message` and `keygate` `TAG_SIGN_CHANNEL_STATE = 4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelVoucherPayload {
    pub channel: [u8; 32],
    pub seq: u64,
    pub cum_fee: u64,
    pub mmr_root: [u8; 32],
    pub receipt_leaf: [u8; 32],
}

impl ChannelVoucherPayload {
    /// Encode the canonical `127`-byte `DRGCHN/STATE/v1` message.
    pub fn encode(&self) -> [u8; STATE_MESSAGE_LEN] {
        let mut out = [0u8; STATE_MESSAGE_LEN];
        out[..15].copy_from_slice(STATE_DOMAIN);
        out[15..47].copy_from_slice(&self.channel);
        out[47..55].copy_from_slice(&self.seq.to_le_bytes());
        out[55..63].copy_from_slice(&self.cum_fee.to_le_bytes());
        out[63..95].copy_from_slice(&self.mmr_root);
        out[95..127].copy_from_slice(&self.receipt_leaf);
        out
    }

    /// Strictly decode a `127`-byte `DRGCHN/STATE/v1` message, rejecting any other length or domain.
    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != STATE_MESSAGE_LEN || &bytes[..15] != STATE_DOMAIN {
            return None;
        }
        Some(Self {
            channel: bytes[15..47].try_into().ok()?,
            seq: u64::from_le_bytes(bytes[47..55].try_into().ok()?),
            cum_fee: u64::from_le_bytes(bytes[55..63].try_into().ok()?),
            mmr_root: bytes[63..95].try_into().ok()?,
            receipt_leaf: bytes[95..127].try_into().ok()?,
        })
    }
}

/// A `127`-byte `DRGCHN/STATE/v1` state voucher paired with its `64`-byte Ed25519 signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedChannelVoucher {
    pub payload: ChannelVoucherPayload,
    pub signature: [u8; 64],
}

/// Self-contained passkey-to-channel delegation bundle (`DRGDEL01`) ready for verification by
/// `dreggference-node`, `keygate`, or another browser client.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DelegationBundle {
    pub profile: PasskeyProfile,
    pub base: u64,
    pub rp_id: Vec<u8>,
    pub origin: String,
    pub key_commitment: [u8; 32],
    pub require_uv: bool,
    pub stored_sign_count: u32,
    pub cdj_len: usize,
    pub pk_chan: [u8; 32],
    pub epoch: u64,
    pub proof: ZkSpinePasskeyProof,
    pub voucher: Option<SignedChannelVoucher>,
}

fn put_bytes(out: &mut Vec<u8>, b: &[u8]) {
    out.extend_from_slice(&(b.len() as u32).to_le_bytes());
    out.extend_from_slice(b);
}

fn take_bytes<'a>(rest: &mut &'a [u8], what: &str) -> Result<&'a [u8], PasskeyError> {
    let err = |reason: String| PasskeyError::Rejected { coprocessor: "delegation-codec", reason };
    if rest.len() < 4 {
        return Err(err(format!("truncated {what} length")));
    }
    let n = u32::from_le_bytes(rest[..4].try_into().unwrap()) as usize;
    *rest = &rest[4..];
    if rest.len() < n {
        return Err(err(format!("truncated {what} body")));
    }
    let (head, tail) = rest.split_at(n);
    *rest = tail;
    Ok(head)
}

fn take_fixed<const N: usize>(rest: &mut &[u8], what: &str) -> Result<[u8; N], PasskeyError> {
    if rest.len() < N {
        return Err(PasskeyError::Rejected {
            coprocessor: "delegation-codec",
            reason: format!("truncated {what} ({N} B)"),
        });
    }
    let (head, tail) = rest.split_at(N);
    *rest = tail;
    Ok(head.try_into().unwrap())
}

impl DelegationBundle {
    /// Derive the exact WebAuthn [`Statement`] for `(self.pk_chan, self.epoch)` without trusting
    /// any externally supplied challenge bytes.
    pub fn statement(&self) -> Statement {
        Statement {
            base: self.base,
            rp_id: self.rp_id.clone(),
            challenge: delegation_challenge(&self.pk_chan, self.epoch).to_vec(),
            origin: self.origin.clone(),
            stored_sign_count: self.stored_sign_count,
            require_uv: self.require_uv,
            key_commitment: self.key_commitment,
            cdj_len: self.cdj_len,
        }
    }

    /// Encode this bundle into canonical `DRGDEL01` wire bytes.
    pub fn to_bytes(&self) -> Vec<u8> {
        let proof_bytes = self.proof.to_bytes();
        let mut out = Vec::with_capacity(128 + self.rp_id.len() + self.origin.len() + proof_bytes.len() + 192);
        out.extend_from_slice(DELEGATION_BUNDLE_MAGIC);
        out.push(DELEGATION_BUNDLE_VERSION);
        out.push(self.profile.tag());
        out.extend_from_slice(&self.base.to_le_bytes());
        put_bytes(&mut out, &self.rp_id);
        put_bytes(&mut out, self.origin.as_bytes());
        out.extend_from_slice(&self.key_commitment);
        out.push(u8::from(self.require_uv));
        out.extend_from_slice(&self.stored_sign_count.to_le_bytes());
        out.extend_from_slice(&(self.cdj_len as u32).to_le_bytes());
        out.extend_from_slice(&self.pk_chan);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        put_bytes(&mut out, &proof_bytes);
        match &self.voucher {
            None => out.push(0),
            Some(v) => {
                out.push(1);
                out.extend_from_slice(&v.payload.encode());
                out.extend_from_slice(&v.signature);
            }
        }
        out
    }

    /// Decode a canonical `DRGDEL01` wire bundle, rejecting unknown versions, profile mismatches,
    /// malformed UTF-8, invalid voucher headers, or trailing bytes.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, PasskeyError> {
        let err = |reason: &str| PasskeyError::Rejected {
            coprocessor: "delegation-codec",
            reason: reason.into(),
        };
        let mut rest = bytes;
        let magic = take_fixed::<8>(&mut rest, "magic")?;
        if &magic != DELEGATION_BUNDLE_MAGIC {
            return Err(err("invalid DRGDEL01 magic"));
        }
        let [ver] = take_fixed::<1>(&mut rest, "version")?;
        if ver != DELEGATION_BUNDLE_VERSION {
            return Err(err("unsupported DRGDEL01 version"));
        }
        let [ptag] = take_fixed::<1>(&mut rest, "profile")?;
        let profile = PasskeyProfile::from_tag(ptag).ok_or_else(|| err("unknown PasskeyProfile tag"))?;
        let base = u64::from_le_bytes(take_fixed::<8>(&mut rest, "base")?);
        let rp_id = take_bytes(&mut rest, "rp_id")?.to_vec();
        let origin_bytes = take_bytes(&mut rest, "origin")?;
        let origin = String::from_utf8(origin_bytes.to_vec()).map_err(|_| err("origin is not UTF-8"))?;
        let key_commitment = take_fixed::<32>(&mut rest, "key_commitment")?;
        let [uv_byte] = take_fixed::<1>(&mut rest, "require_uv")?;
        if uv_byte > 1 {
            return Err(err("non-canonical require_uv flag"));
        }
        let stored_sign_count = u32::from_le_bytes(take_fixed::<4>(&mut rest, "stored_sign_count")?);
        let cdj_len = u32::from_le_bytes(take_fixed::<4>(&mut rest, "cdj_len")?) as usize;
        let pk_chan = take_fixed::<32>(&mut rest, "pk_chan")?;
        let epoch = u64::from_le_bytes(take_fixed::<8>(&mut rest, "epoch")?);
        let proof_bytes = take_bytes(&mut rest, "proof")?;
        let proof = ZkSpinePasskeyProof::from_bytes(proof_bytes)?;
        if proof.profile != profile {
            return Err(err("bundle profile tag disagrees with inner ZkSpinePasskeyProof"));
        }
        let [has_voucher] = take_fixed::<1>(&mut rest, "has_voucher")?;
        let voucher = match has_voucher {
            0 => None,
            1 => {
                let msg = take_fixed::<STATE_MESSAGE_LEN>(&mut rest, "voucher_msg")?;
                let payload = ChannelVoucherPayload::decode(&msg)
                    .ok_or_else(|| err("voucher message does not begin with DRGCHN/STATE/v1"))?;
                let signature = take_fixed::<64>(&mut rest, "voucher_sig")?;
                Some(SignedChannelVoucher { payload, signature })
            }
            _ => return Err(err("non-canonical has_voucher tag")),
        };
        if !rest.is_empty() {
            return Err(err("trailing bytes after DRGDEL01 bundle"));
        }
        Ok(Self {
            profile,
            base,
            rp_id,
            origin,
            key_commitment,
            require_uv: uv_byte == 1,
            stored_sign_count,
            cdj_len,
            pk_chan,
            epoch,
            proof,
            voucher,
        })
    }

    /// Verify the zero-knowledge passkey delegation proof over `delegation_challenge(&pk_chan, epoch)`
    /// and, if present, verify the attached `127`-byte `DRGCHN/STATE/v1` voucher under `pk_chan`.
    pub fn verify_with<F>(&self, verify_ed25519: F) -> Result<Option<ChannelVoucherPayload>, PasskeyError>
    where
        F: FnOnce(&[u8; 32], &[u8], &[u8; 64]) -> bool,
    {
        if self.proof.profile != self.profile {
            return Err(PasskeyError::Rejected {
                coprocessor: "profile",
                reason: "bundle profile mismatches proof profile".into(),
            });
        }
        let stmt = self.statement();
        let sys = ZkPasskeySystem::new(&stmt)?;
        sys.verify_spine_with_profile(&stmt, self.profile, &self.proof)?;
        match &self.voucher {
            None => Ok(None),
            Some(v) => {
                let msg = v.payload.encode();
                if !verify_ed25519(&self.pk_chan, &msg, &v.signature) {
                    return Err(PasskeyError::Rejected {
                        coprocessor: "ed25519-voucher",
                        reason: "DRGCHN01 voucher signature rejected under delegated pk_chan".into(),
                    });
                }
                Ok(Some(v.payload))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn voucher_payload_roundtrip_and_domain_guard() {
        let p = ChannelVoucherPayload {
            channel: [0xC4; 32],
            seq: 7,
            cum_fee: 12_500,
            mmr_root: [0xAA; 32],
            receipt_leaf: [0xBB; 32],
        };
        let enc = p.encode();
        assert_eq!(enc.len(), STATE_MESSAGE_LEN);
        assert_eq!(&enc[..15], STATE_DOMAIN);
        assert_eq!(ChannelVoucherPayload::decode(&enc), Some(p));
        assert!(ChannelVoucherPayload::decode(&enc[..126]).is_none());
        let mut wrong_dom = enc;
        wrong_dom[0] ^= 1;
        assert!(ChannelVoucherPayload::decode(&wrong_dom).is_none());
    }
}
