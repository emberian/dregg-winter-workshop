//! `DRGCHN01` inference-channel state signing (`TAG_SIGN_CHANNEL_STATE = 4`).
//!
//! An agent that streams many delay-tolerant prompts to one bonded worker pays
//! through an off-chain channel: after each response it needs the channel
//! user's Ed25519 signature over the new cumulative state. This module is the
//! closed grammar and the stateful policy under which the broker gives that
//! signature.
//!
//! # Action grammar
//!
//! Canonical dCBOR (RFC 8949 §4.2), exactly this array and nothing else:
//!
//! ```text
//! [4, channel_id: bstr .size 32, seq: uint, cum_fee: uint, delta_fee: uint,
//!  settled_mmr_root: bstr .size 32, receipt_leaf: bstr .size 32,
//!  settled_freivalds_ok: 0 / 1]
//! ```
//!
//! The three byte strings are fixed-width digests in fixed positions. It is a
//! separate grammar from [`crate::DcborTreeAut`], which keeps refusing every
//! byte string, so neither signer accepts the other's actions.
//!
//! # Signed message
//!
//! ```text
//! "DRGCHN/STATE/v1" || channel_id (32) || seq (u64 LE) || cum_fee (u64 LE)
//!                   || settled_mmr_root (32) || receipt_leaf (32)
//! ```
//!
//! 127 bytes. The first two bytes (`'D'`, `'R'`) read as a legacy Solana
//! message header would claim 68 required signatures of which 82 are
//! read-only, which message sanitization refuses, so this signature can never
//! authorize a transaction.
//!
//! # What the policy bounds, and what it does not
//!
//! `settled_freivalds_ok` is the caller's own statement that it checked the
//! response. The broker holds no weights or masks and cannot check it: the
//! flag stops an honest client from paying for a response it has not settled,
//! and nothing more. Against a hostile caller the bounds are the monotonic
//! sequence, the exact cumulative-fee accounting, the per-prompt cap, the
//! deposit cap and the sliding-window velocity cap.

use dsig_field::dcbor::{self, Cbor};
use ring::signature::{self, Ed25519KeyPair, KeyPair};
use thiserror::Error;

/// Action tag for signing a channel state.
pub const TAG_SIGN_CHANNEL_STATE: u8 = 4;
/// Longest canonical encoding of a channel-state action (every integer at its
/// widest).
pub const MAX_CHANNEL_ACTION_DCBOR_BYTES: usize = 132;
/// Domain prefix of the signed channel state, shared with the on-chain program.
pub const CHANNEL_STATE_DOMAIN: &[u8; 15] = b"DRGCHN/STATE/v1";
/// `channel_id || seq || cum_fee || settled_mmr_root || receipt_leaf`.
pub const CHANNEL_STATE_LEN: usize = 112;
/// Length of the signed message: domain then state.
pub const CHANNEL_STATE_MESSAGE_LEN: usize = CHANNEL_STATE_DOMAIN.len() + CHANNEL_STATE_LEN;
/// Domain of the owner's signature over a [`ChannelPolicy`].
pub const CHANNEL_POLICY_SIGN_DOMAIN: &str = "keygate-solana-policy/channel-policy/v1";
/// Canonical encoded length of a [`ChannelPolicy`].
pub const CHANNEL_POLICY_LEN: usize = 4 * 32 + 5 * 8 + 4;
/// Canonical encoded length of a [`SignedChannelPolicy`].
pub const SIGNED_CHANNEL_POLICY_LEN: usize = CHANNEL_POLICY_LEN + 64;
/// Longest velocity window an owner can ask for (one year).
pub const MAX_WINDOW_SECS: u64 = 366 * 24 * 60 * 60;
/// Largest forward jump of `seq` in one signature. Skipping is legitimate
/// (a failed prompt is never signed); jumping to the end of the sequence space
/// would leave the channel unable to sign again.
pub const MAX_SEQ_STEP: u64 = 1 << 20;
/// The velocity window is kept as this many buckets, which bounds the ledger.
const WINDOW_BUCKETS: u64 = 64;
/// Most buckets that can overlap one window.
pub const MAX_WINDOW_ENTRIES: usize = WINDOW_BUCKETS as usize + 2;

#[derive(Clone, Debug, PartialEq, Eq, Error)]
pub enum ChannelError {
    #[error("channel action exceeds {MAX_CHANNEL_ACTION_DCBOR_BYTES} bytes")]
    PayloadTooLarge,
    #[error("malformed or non-canonical dCBOR encoding")]
    InvalidDcbor,
    #[error("not a channel-state action: {0}")]
    Grammar(&'static str),
    #[error("invalid channel policy: {0}")]
    InvalidPolicy(&'static str),
    #[error("invalid owner Ed25519 signature on channel policy")]
    InvalidOwnerSignature,
    #[error("policy update must strictly increase policy_version (got {got}, current {current})")]
    StalePolicyVersion { got: u64, current: u64 },
    #[error("policy update changed the channel id, signing key or owner")]
    PolicyIdentityMismatch,
    #[error("action names a different channel")]
    ChannelMismatch,
    #[error("response is not settled (settled_freivalds_ok = false); refusing to pay for it")]
    UnsettledResponse,
    #[error("sequence must advance: got {got}, last signed {last}")]
    SequenceNotAdvanced { got: u64, last: u64 },
    #[error("sequence jumps too far: got {got}, last signed {last} (step limit {MAX_SEQ_STEP})")]
    SequenceStepTooLarge { got: u64, last: u64 },
    #[error("per-prompt fee cap exceeded: {delta_fee} > {max_fee}")]
    PerPromptFeeExceeded { delta_fee: u64, max_fee: u64 },
    #[error("cumulative fee must equal {last} + {delta_fee}, got {got}")]
    CumulativeFeeMismatch { got: u64, last: u64, delta_fee: u64 },
    #[error("cumulative fee {cum_fee} exceeds the deposit cap {deposit_cap}")]
    DepositCapExceeded { cum_fee: u64, deposit_cap: u64 },
    #[error("spend velocity cap exceeded: {projected} > {cap} over {window_secs} s")]
    VelocityExceeded {
        projected: u64,
        cap: u64,
        window_secs: u64,
    },
    #[error("arithmetic overflow in channel accounting")]
    ArithmeticOverflow,
    #[error("prepared update is stale; the channel moved on")]
    StalePrepared,
    #[error("invalid channel ledger: {0}")]
    InvalidLedger(&'static str),
}

/// The one thing a channel caller can ask for: sign this next state.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelStateUpdate {
    pub channel_id: [u8; 32],
    pub seq: u64,
    pub cum_fee: u64,
    pub delta_fee: u64,
    pub settled_mmr_root: [u8; 32],
    pub receipt_leaf: [u8; 32],
    pub settled_freivalds_ok: bool,
}

impl ChannelStateUpdate {
    pub fn to_dcbor_bytes(&self) -> Vec<u8> {
        dcbor::encode_to_vec(&Cbor::Array(vec![
            Cbor::Uint(u64::from(TAG_SIGN_CHANNEL_STATE)),
            Cbor::Bytes(self.channel_id.to_vec()),
            Cbor::Uint(self.seq),
            Cbor::Uint(self.cum_fee),
            Cbor::Uint(self.delta_fee),
            Cbor::Bytes(self.settled_mmr_root.to_vec()),
            Cbor::Bytes(self.receipt_leaf.to_vec()),
            Cbor::Uint(u64::from(self.settled_freivalds_ok)),
        ]))
    }

    /// Strict decoding: canonical dCBOR of exactly the documented shape.
    pub fn from_dcbor_bytes(bytes: &[u8]) -> Result<Self, ChannelError> {
        if bytes.len() > MAX_CHANNEL_ACTION_DCBOR_BYTES {
            return Err(ChannelError::PayloadTooLarge);
        }
        let Cbor::Array(items) = dcbor::decode(bytes).ok_or(ChannelError::InvalidDcbor)? else {
            return Err(ChannelError::Grammar("root is not an array"));
        };
        let [tag, channel_id, seq, cum_fee, delta_fee, root, leaf, ok] = items.as_slice() else {
            return Err(ChannelError::Grammar("arity is not 8"));
        };
        if *tag != Cbor::Uint(u64::from(TAG_SIGN_CHANNEL_STATE)) {
            return Err(ChannelError::Grammar("tag is not 4"));
        }
        let uint = |node: &Cbor| match node {
            Cbor::Uint(v) => Ok(*v),
            _ => Err(ChannelError::Grammar("expected an unsigned integer")),
        };
        let digest = |node: &Cbor| match node {
            Cbor::Bytes(b) => <[u8; 32]>::try_from(b.as_slice())
                .map_err(|_| ChannelError::Grammar("byte string is not 32 bytes")),
            _ => Err(ChannelError::Grammar("expected a 32-byte string")),
        };
        Ok(Self {
            channel_id: digest(channel_id)?,
            seq: uint(seq)?,
            cum_fee: uint(cum_fee)?,
            delta_fee: uint(delta_fee)?,
            settled_mmr_root: digest(root)?,
            receipt_leaf: digest(leaf)?,
            settled_freivalds_ok: match uint(ok)? {
                0 => false,
                1 => true,
                _ => return Err(ChannelError::Grammar("flag is not 0 or 1")),
            },
        })
    }

    /// The exact bytes the channel user signs.
    pub fn signing_message(&self) -> [u8; CHANNEL_STATE_MESSAGE_LEN] {
        channel_state_message(
            &self.channel_id,
            self.seq,
            self.cum_fee,
            &self.settled_mmr_root,
            &self.receipt_leaf,
        )
    }
}

/// `"DRGCHN/STATE/v1" || channel_id || seq || cum_fee || root || leaf`.
pub fn channel_state_message(
    channel_id: &[u8; 32],
    seq: u64,
    cum_fee: u64,
    settled_mmr_root: &[u8; 32],
    receipt_leaf: &[u8; 32],
) -> [u8; CHANNEL_STATE_MESSAGE_LEN] {
    let mut out = [0u8; CHANNEL_STATE_MESSAGE_LEN];
    out[..15].copy_from_slice(CHANNEL_STATE_DOMAIN);
    out[15..47].copy_from_slice(channel_id);
    out[47..55].copy_from_slice(&seq.to_le_bytes());
    out[55..63].copy_from_slice(&cum_fee.to_le_bytes());
    out[63..95].copy_from_slice(settled_mmr_root);
    out[95..].copy_from_slice(receipt_leaf);
    out
}

/// Owner-authored limits for one channel. Fees are in the channel's payment
/// mint's base units.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelPolicy {
    /// The identifier that appears in the signed state.
    pub channel_id: [u8; 32],
    /// Selects the broker-held signing key.
    pub key_id: [u8; 32],
    pub owner_pubkey: [u8; 32],
    /// Public key of the broker-held channel signing key.
    pub broker_pubkey: [u8; 32],
    pub policy_version: u64,
    /// Ceiling on the cumulative fee: the channel's escrowed deposit.
    pub deposit_cap: u64,
    pub max_fee_per_prompt: u64,
    pub window_secs: u64,
    /// Ceiling on fees newly signed within any `window_secs`.
    pub window_fee_cap: u64,
    /// The one peer uid that may ask for signatures on this channel.
    pub agent_uid: u32,
}

impl ChannelPolicy {
    pub fn validate(&self) -> Result<(), ChannelError> {
        if self.channel_id == [0; 32] {
            return Err(ChannelError::InvalidPolicy("zero channel_id"));
        }
        if self.owner_pubkey == [0; 32] || self.broker_pubkey == [0; 32] {
            return Err(ChannelError::InvalidPolicy("zero owner or broker pubkey"));
        }
        if self.policy_version == 0 {
            return Err(ChannelError::InvalidPolicy("policy_version must be >= 1"));
        }
        if self.window_secs == 0 || self.window_secs > MAX_WINDOW_SECS {
            return Err(ChannelError::InvalidPolicy("window_secs out of range"));
        }
        Ok(())
    }

    pub fn to_canonical_bytes(&self) -> [u8; CHANNEL_POLICY_LEN] {
        let mut out = [0u8; CHANNEL_POLICY_LEN];
        out[0..32].copy_from_slice(&self.channel_id);
        out[32..64].copy_from_slice(&self.key_id);
        out[64..96].copy_from_slice(&self.owner_pubkey);
        out[96..128].copy_from_slice(&self.broker_pubkey);
        out[128..136].copy_from_slice(&self.policy_version.to_le_bytes());
        out[136..144].copy_from_slice(&self.deposit_cap.to_le_bytes());
        out[144..152].copy_from_slice(&self.max_fee_per_prompt.to_le_bytes());
        out[152..160].copy_from_slice(&self.window_secs.to_le_bytes());
        out[160..168].copy_from_slice(&self.window_fee_cap.to_le_bytes());
        out[168..172].copy_from_slice(&self.agent_uid.to_le_bytes());
        out
    }

    pub fn from_canonical_bytes(bytes: &[u8; CHANNEL_POLICY_LEN]) -> Self {
        let key = |at: usize| <[u8; 32]>::try_from(&bytes[at..at + 32]).expect("32");
        let word =
            |at: usize| u64::from_le_bytes(<[u8; 8]>::try_from(&bytes[at..at + 8]).expect("8"));
        Self {
            channel_id: key(0),
            key_id: key(32),
            owner_pubkey: key(64),
            broker_pubkey: key(96),
            policy_version: word(128),
            deposit_cap: word(136),
            max_fee_per_prompt: word(144),
            window_secs: word(152),
            window_fee_cap: word(160),
            agent_uid: u32::from_le_bytes(bytes[168..172].try_into().expect("4")),
        }
    }

    pub fn signing_digest(&self) -> [u8; 32] {
        blake3::derive_key(CHANNEL_POLICY_SIGN_DOMAIN, &self.to_canonical_bytes())
    }
}

/// A [`ChannelPolicy`] under its owner's Ed25519 signature.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedChannelPolicy {
    pub policy: ChannelPolicy,
    pub owner_signature: [u8; 64],
}

impl SignedChannelPolicy {
    pub fn sign(policy: ChannelPolicy, owner: &Ed25519KeyPair) -> Result<Self, ChannelError> {
        policy.validate()?;
        if owner.public_key().as_ref() != policy.owner_pubkey.as_slice() {
            return Err(ChannelError::InvalidOwnerSignature);
        }
        let owner_signature = owner
            .sign(&policy.signing_digest())
            .as_ref()
            .try_into()
            .map_err(|_| ChannelError::InvalidOwnerSignature)?;
        Ok(Self {
            policy,
            owner_signature,
        })
    }

    pub fn verify(&self) -> Result<(), ChannelError> {
        self.policy.validate()?;
        signature::UnparsedPublicKey::new(&signature::ED25519, &self.policy.owner_pubkey)
            .verify(&self.policy.signing_digest(), &self.owner_signature)
            .map_err(|_| ChannelError::InvalidOwnerSignature)
    }

    pub fn to_bytes(&self) -> [u8; SIGNED_CHANNEL_POLICY_LEN] {
        let mut out = [0u8; SIGNED_CHANNEL_POLICY_LEN];
        out[..CHANNEL_POLICY_LEN].copy_from_slice(&self.policy.to_canonical_bytes());
        out[CHANNEL_POLICY_LEN..].copy_from_slice(&self.owner_signature);
        out
    }

    /// Decode and verify.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, ChannelError> {
        let bytes: &[u8; SIGNED_CHANNEL_POLICY_LEN] = bytes
            .try_into()
            .map_err(|_| ChannelError::InvalidPolicy("wrong encoded length"))?;
        let signed = Self {
            policy: ChannelPolicy::from_canonical_bytes(
                bytes[..CHANNEL_POLICY_LEN].try_into().expect("policy"),
            ),
            owner_signature: bytes[CHANNEL_POLICY_LEN..].try_into().expect("64"),
        };
        signed.verify()?;
        Ok(signed)
    }
}

/// Everything the policy must remember between signatures. The broker makes
/// it durable before releasing a signature.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct ChannelLedger {
    pub last_seq: u64,
    pub last_cum_fee: u64,
    /// Latest time seen; the window never runs backwards from it.
    pub last_unix_s: u64,
    /// `(bucket start, fees signed in the bucket)`, oldest first.
    pub window: Vec<(u64, u64)>,
}

impl ChannelLedger {
    pub fn validate(&self) -> Result<(), ChannelError> {
        if self.window.len() > MAX_WINDOW_ENTRIES {
            return Err(ChannelError::InvalidLedger("too many window entries"));
        }
        if self.window.windows(2).any(|pair| pair[0].0 >= pair[1].0) {
            return Err(ChannelError::InvalidLedger("window entries out of order"));
        }
        Ok(())
    }
}

/// An admitted update and the ledger that results from signing it.
#[derive(Clone, Debug)]
pub struct PreparedChannelUpdate {
    pub update: ChannelStateUpdate,
    pub policy_version: u64,
    pub next: ChannelLedger,
    base_seq: u64,
    policy_hash: [u8; 32],
}

/// Deterministic stateful policy for one channel. Time is an argument; the
/// broker supplies its own clock, never the caller's.
#[derive(Clone, Debug)]
pub struct ChannelPolicyEngine {
    signed: SignedChannelPolicy,
    ledger: ChannelLedger,
}

impl ChannelPolicyEngine {
    pub fn new(signed: SignedChannelPolicy, ledger: ChannelLedger) -> Result<Self, ChannelError> {
        signed.verify()?;
        ledger.validate()?;
        Ok(Self { signed, ledger })
    }

    pub fn policy(&self) -> &ChannelPolicy {
        &self.signed.policy
    }

    pub fn signed_policy(&self) -> &SignedChannelPolicy {
        &self.signed
    }

    pub fn ledger(&self) -> &ChannelLedger {
        &self.ledger
    }

    /// Check that `next` may replace the current policy.
    pub fn check_update(&self, next: &SignedChannelPolicy) -> Result<(), ChannelError> {
        next.verify()?;
        let current = &self.signed.policy;
        if next.policy.channel_id != current.channel_id
            || next.policy.key_id != current.key_id
            || next.policy.owner_pubkey != current.owner_pubkey
            || next.policy.broker_pubkey != current.broker_pubkey
        {
            return Err(ChannelError::PolicyIdentityMismatch);
        }
        if next.policy.policy_version <= current.policy_version {
            return Err(ChannelError::StalePolicyVersion {
                got: next.policy.policy_version,
                current: current.policy_version,
            });
        }
        Ok(())
    }

    /// Replace the policy, keeping the ledger. Spend already recorded in the
    /// window is re-bucketed at its latest possible time, so changing
    /// `window_secs` never forgets it early.
    pub fn update_policy(&mut self, next: SignedChannelPolicy) -> Result<(), ChannelError> {
        self.check_update(&next)?;
        let old_width = bucket_width(self.signed.policy.window_secs);
        let new_width = bucket_width(next.policy.window_secs);
        if old_width != new_width {
            let now = self.ledger.last_unix_s;
            let oldest = now.saturating_sub(self.signed.policy.window_secs);
            let spent = self
                .ledger
                .window
                .iter()
                .filter(|&&(start, _)| start.saturating_add(old_width - 1) >= oldest)
                .try_fold(0u64, |sum, &(_, fee)| sum.checked_add(fee))
                .ok_or(ChannelError::ArithmeticOverflow)?;
            self.ledger.window = if spent == 0 {
                Vec::new()
            } else {
                vec![(now - now % new_width, spent)]
            };
        }
        self.signed = next;
        Ok(())
    }

    /// Admit `update` at time `now_unix_s` without changing anything.
    pub fn prepare(
        &self,
        update: ChannelStateUpdate,
        now_unix_s: u64,
    ) -> Result<PreparedChannelUpdate, ChannelError> {
        let policy = &self.signed.policy;
        let ledger = &self.ledger;
        if update.channel_id != policy.channel_id {
            return Err(ChannelError::ChannelMismatch);
        }
        if !update.settled_freivalds_ok {
            return Err(ChannelError::UnsettledResponse);
        }
        if update.seq <= ledger.last_seq {
            return Err(ChannelError::SequenceNotAdvanced {
                got: update.seq,
                last: ledger.last_seq,
            });
        }
        if update.seq - ledger.last_seq > MAX_SEQ_STEP {
            return Err(ChannelError::SequenceStepTooLarge {
                got: update.seq,
                last: ledger.last_seq,
            });
        }
        if update.delta_fee > policy.max_fee_per_prompt {
            return Err(ChannelError::PerPromptFeeExceeded {
                delta_fee: update.delta_fee,
                max_fee: policy.max_fee_per_prompt,
            });
        }
        let cum_fee = ledger
            .last_cum_fee
            .checked_add(update.delta_fee)
            .ok_or(ChannelError::ArithmeticOverflow)?;
        if update.cum_fee != cum_fee {
            return Err(ChannelError::CumulativeFeeMismatch {
                got: update.cum_fee,
                last: ledger.last_cum_fee,
                delta_fee: update.delta_fee,
            });
        }
        if cum_fee > policy.deposit_cap {
            return Err(ChannelError::DepositCapExceeded {
                cum_fee,
                deposit_cap: policy.deposit_cap,
            });
        }

        // A bucket counts while its last second is still inside the window,
        // so the sum can only overstate the spend of the true window.
        let now = now_unix_s.max(ledger.last_unix_s);
        let width = bucket_width(policy.window_secs);
        let oldest = now.saturating_sub(policy.window_secs);
        let mut window: Vec<(u64, u64)> = ledger
            .window
            .iter()
            .copied()
            .filter(|&(start, _)| start.saturating_add(width - 1) >= oldest)
            .collect();
        let projected = window
            .iter()
            .try_fold(update.delta_fee, |sum, &(_, fee)| sum.checked_add(fee))
            .ok_or(ChannelError::ArithmeticOverflow)?;
        if projected > policy.window_fee_cap {
            return Err(ChannelError::VelocityExceeded {
                projected,
                cap: policy.window_fee_cap,
                window_secs: policy.window_secs,
            });
        }
        if update.delta_fee > 0 {
            let start = now - now % width;
            match window.last_mut() {
                Some((last, fee)) if *last >= start => {
                    *fee = fee
                        .checked_add(update.delta_fee)
                        .ok_or(ChannelError::ArithmeticOverflow)?;
                }
                _ => window.push((start, update.delta_fee)),
            }
        }

        Ok(PreparedChannelUpdate {
            update,
            policy_version: policy.policy_version,
            next: ChannelLedger {
                last_seq: update.seq,
                last_cum_fee: cum_fee,
                last_unix_s: now,
                window,
            },
            base_seq: ledger.last_seq,
            policy_hash: policy.signing_digest(),
        })
    }

    /// Advance to a prepared ledger. Refused if the channel or policy moved
    /// since [`Self::prepare`].
    pub fn commit(&mut self, prepared: &PreparedChannelUpdate) -> Result<(), ChannelError> {
        if prepared.base_seq != self.ledger.last_seq
            || prepared.policy_hash != self.signed.policy.signing_digest()
        {
            return Err(ChannelError::StalePrepared);
        }
        self.ledger = prepared.next.clone();
        Ok(())
    }
}

fn bucket_width(window_secs: u64) -> u64 {
    window_secs.div_ceil(WINDOW_BUCKETS).max(1)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{AgentVaultAction, SchemaError};

    const CHANNEL: [u8; 32] = [0xC1; 32];
    const T0: u64 = 1_800_000_000;

    fn owner() -> Ed25519KeyPair {
        Ed25519KeyPair::from_seed_unchecked(&[0x11; 32]).unwrap()
    }

    fn policy() -> ChannelPolicy {
        ChannelPolicy {
            channel_id: CHANNEL,
            key_id: [0x0D; 32],
            owner_pubkey: owner().public_key().as_ref().try_into().unwrap(),
            broker_pubkey: [0x22; 32],
            policy_version: 1,
            deposit_cap: 1_000,
            max_fee_per_prompt: 100,
            window_secs: 3_600,
            window_fee_cap: 250,
            agent_uid: 1000,
        }
    }

    fn engine_with(policy: ChannelPolicy, ledger: ChannelLedger) -> ChannelPolicyEngine {
        let signed = SignedChannelPolicy::sign(policy, &owner()).unwrap();
        ChannelPolicyEngine::new(signed, ledger).unwrap()
    }

    fn update(seq: u64, cum_fee: u64, delta_fee: u64) -> ChannelStateUpdate {
        ChannelStateUpdate {
            channel_id: CHANNEL,
            seq,
            cum_fee,
            delta_fee,
            settled_mmr_root: [0xAA; 32],
            receipt_leaf: [0xBB; 32],
            settled_freivalds_ok: true,
        }
    }

    fn sign(
        engine: &mut ChannelPolicyEngine,
        update: ChannelStateUpdate,
        now: u64,
    ) -> Result<(), ChannelError> {
        let prepared = engine.prepare(update, now)?;
        engine.commit(&prepared)
    }

    #[test]
    fn signed_message_layout_is_pinned() {
        let message = channel_state_message(
            &[0x01; 32],
            0x0807_0605_0403_0201,
            0x1817_1615_1413_1211,
            &[0x02; 32],
            &[0x03; 32],
        );
        let mut expected = b"DRGCHN/STATE/v1".to_vec();
        expected.extend([0x01; 32]);
        expected.extend([1, 2, 3, 4, 5, 6, 7, 8]);
        expected.extend([0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18]);
        expected.extend([0x02; 32]);
        expected.extend([0x03; 32]);
        assert_eq!(message.as_slice(), expected.as_slice());
        assert_eq!(message.len(), 127);
        // Legacy Solana header: num_readonly_signed must be below
        // num_required_signatures, so these bytes are not a message.
        assert!(message[1] >= message[0]);
    }

    #[test]
    fn dcbor_roundtrips_at_both_integer_extremes() {
        for value in [0, 23, 24, u64::MAX] {
            let wide = update(value, value, value);
            let bytes = wide.to_dcbor_bytes();
            assert!(bytes.len() <= MAX_CHANNEL_ACTION_DCBOR_BYTES);
            assert_eq!(ChannelStateUpdate::from_dcbor_bytes(&bytes), Ok(wide));
        }
        assert_eq!(
            update(u64::MAX, u64::MAX, u64::MAX).to_dcbor_bytes().len(),
            MAX_CHANNEL_ACTION_DCBOR_BYTES
        );
    }

    #[test]
    fn rejects_malformed_and_non_canonical_dcbor() {
        let good = update(1, 5, 5).to_dcbor_bytes();
        let decode = ChannelStateUpdate::from_dcbor_bytes;

        let mut trailing = good.clone();
        trailing.push(0);
        assert_eq!(decode(&trailing), Err(ChannelError::InvalidDcbor));
        assert_eq!(
            decode(&good[..good.len() - 1]),
            Err(ChannelError::InvalidDcbor)
        );

        // Non-minimal integer: tag 4 as `0x18 0x04`.
        let mut long_tag = vec![good[0], 0x18, 0x04];
        long_tag.extend_from_slice(&good[2..]);
        assert_eq!(decode(&long_tag), Err(ChannelError::InvalidDcbor));

        // Indefinite-length array and a CBOR boolean for the flag.
        let mut indefinite = good.clone();
        indefinite[0] = 0x9f;
        indefinite.push(0xff);
        assert_eq!(decode(&indefinite), Err(ChannelError::InvalidDcbor));
        let mut boolean = good.clone();
        *boolean.last_mut().unwrap() = 0xf5;
        assert_eq!(decode(&boolean), Err(ChannelError::InvalidDcbor));
        let mut two = good.clone();
        *two.last_mut().unwrap() = 2;
        assert!(matches!(decode(&two), Err(ChannelError::Grammar(_))));

        assert_eq!(
            decode(&[0u8; MAX_CHANNEL_ACTION_DCBOR_BYTES + 1]),
            Err(ChannelError::PayloadTooLarge)
        );

        let Some(Cbor::Array(items)) = dcbor::decode(&good) else {
            panic!("array")
        };
        let reshaped = |edit: &dyn Fn(&mut Vec<Cbor>)| {
            let mut items = items.clone();
            edit(&mut items);
            decode(&dcbor::encode_to_vec(&Cbor::Array(items)))
        };
        for edit in [
            &(|v: &mut Vec<Cbor>| v[0] = Cbor::Uint(0)) as &dyn Fn(&mut Vec<Cbor>),
            &|v| v[1] = Cbor::Bytes(vec![0xC1; 31]),
            &|v| v[1] = Cbor::Uint(1),
            &|v| v[2] = Cbor::Nint(0),
            &|v| v[5] = Cbor::Text(b"drain".to_vec()),
            &|v| v[6] = Cbor::Array(vec![]),
            &|v| {
                v.pop();
            },
        ] {
            assert!(matches!(reshaped(edit), Err(ChannelError::Grammar(_))));
        }
    }

    #[test]
    fn vault_and_channel_grammars_refuse_each_other() {
        let channel = update(1, 5, 5).to_dcbor_bytes();
        assert_eq!(
            AgentVaultAction::from_dcbor_bytes(&channel),
            Err(SchemaError::FreeTextOrBytesForbidden)
        );
        let vault = AgentVaultAction::EmergencyPause {
            deadline_slot: 9,
            nonce: 1,
        }
        .to_dcbor_bytes();
        assert!(matches!(
            ChannelStateUpdate::from_dcbor_bytes(&vault),
            Err(ChannelError::Grammar(_))
        ));
    }

    #[test]
    fn rejects_sequence_rollback_replay_and_exhaustion() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        assert_eq!(
            sign(&mut engine, update(0, 5, 5), T0),
            Err(ChannelError::SequenceNotAdvanced { got: 0, last: 0 })
        );
        sign(&mut engine, update(7, 10, 10), T0).unwrap();
        for stale in [7, 6, 1] {
            assert_eq!(
                sign(&mut engine, update(stale, 20, 10), T0),
                Err(ChannelError::SequenceNotAdvanced {
                    got: stale,
                    last: 7
                })
            );
        }
        assert_eq!(
            sign(&mut engine, update(u64::MAX, 20, 10), T0),
            Err(ChannelError::SequenceStepTooLarge {
                got: u64::MAX,
                last: 7
            })
        );
        sign(&mut engine, update(7 + MAX_SEQ_STEP, 20, 10), T0).unwrap();
    }

    #[test]
    fn rejects_unsettled_response_and_other_channel() {
        let engine = engine_with(policy(), ChannelLedger::default());
        let mut unsettled = update(1, 5, 5);
        unsettled.settled_freivalds_ok = false;
        assert_eq!(
            engine.prepare(unsettled, T0).unwrap_err(),
            ChannelError::UnsettledResponse
        );
        let mut elsewhere = update(1, 5, 5);
        elsewhere.channel_id = [0xC2; 32];
        assert_eq!(
            engine.prepare(elsewhere, T0).unwrap_err(),
            ChannelError::ChannelMismatch
        );
    }

    #[test]
    fn rejects_fee_misaccounting_cap_breach_and_overflow() {
        let mut roomy = policy();
        roomy.window_fee_cap = u64::MAX;
        let mut engine = engine_with(roomy, ChannelLedger::default());
        assert_eq!(
            sign(&mut engine, update(1, 101, 101), T0),
            Err(ChannelError::PerPromptFeeExceeded {
                delta_fee: 101,
                max_fee: 100
            })
        );
        sign(&mut engine, update(1, 100, 100), T0).unwrap();
        // Understating and overstating the cumulative fee both fail.
        for claimed in [99, 100, 151, 0] {
            assert_eq!(
                sign(&mut engine, update(2, claimed, 50), T0),
                Err(ChannelError::CumulativeFeeMismatch {
                    got: claimed,
                    last: 100,
                    delta_fee: 50
                })
            );
        }
        for seq in 2..=10 {
            sign(&mut engine, update(seq, seq * 100, 100), T0).unwrap();
        }
        assert_eq!(
            sign(&mut engine, update(11, 1_001, 1), T0),
            Err(ChannelError::DepositCapExceeded {
                cum_fee: 1_001,
                deposit_cap: 1_000
            })
        );
        // A zero-fee state at the cap is still signable.
        sign(&mut engine, update(11, 1_000, 0), T0).unwrap();

        let mut unbounded = policy();
        unbounded.deposit_cap = u64::MAX;
        unbounded.max_fee_per_prompt = u64::MAX;
        unbounded.window_fee_cap = u64::MAX;
        let full = ChannelLedger {
            last_seq: 1,
            last_cum_fee: u64::MAX - 1,
            last_unix_s: T0,
            window: Vec::new(),
        };
        assert_eq!(
            engine_with(unbounded, full)
                .prepare(update(2, 0, 2), T0)
                .unwrap_err(),
            ChannelError::ArithmeticOverflow
        );
    }

    #[test]
    fn velocity_window_binds_expires_and_ignores_clock_rollback() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        sign(&mut engine, update(1, 100, 100), T0).unwrap();
        sign(&mut engine, update(2, 200, 100), T0 + 10).unwrap();
        let breach = Err(ChannelError::VelocityExceeded {
            projected: 300,
            cap: 250,
            window_secs: 3_600,
        });
        assert_eq!(sign(&mut engine, update(3, 300, 100), T0 + 20), breach);
        // Still inside the window one second before it closes.
        assert_eq!(sign(&mut engine, update(3, 300, 100), T0 + 3_600), breach);
        // A clock that steps back does not move the window.
        assert_eq!(sign(&mut engine, update(3, 300, 100), 0), breach);
        // Buckets are 57 s wide: expiry is late by less than one bucket.
        sign(&mut engine, update(3, 300, 100), T0 + 3_600 + 70).unwrap();
        assert!(engine.ledger().window.len() <= MAX_WINDOW_ENTRIES);
    }

    #[test]
    fn velocity_never_undercounts_and_the_ledger_stays_bounded() {
        let mut p = policy();
        p.deposit_cap = u64::MAX;
        p.window_secs = 1_000;
        p.window_fee_cap = 50;
        let mut engine = engine_with(p, ChannelLedger::default());
        let mut accepted: Vec<u64> = Vec::new();
        let (mut seq, mut cum) = (0u64, 0u64);
        for step in 0..5_000u64 {
            let now = T0 + step * 7;
            if sign(&mut engine, update(seq + 1, cum + 1, 1), now).is_ok() {
                seq += 1;
                cum += 1;
                accepted.push(now);
            }
            let in_window = accepted.iter().filter(|&&t| t + 1_000 >= now).count();
            assert!(in_window <= 50, "step {step}: {in_window}");
            assert!(engine.ledger().window.len() <= MAX_WINDOW_ENTRIES);
        }
        assert!(accepted.len() > 1_000, "the window must keep reopening");
    }

    #[test]
    fn prepared_updates_go_stale() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        let first = engine.prepare(update(1, 5, 5), T0).unwrap();
        let rival = engine.prepare(update(2, 5, 5), T0).unwrap();
        engine.commit(&first).unwrap();
        assert_eq!(engine.commit(&rival), Err(ChannelError::StalePrepared));

        let next = engine.prepare(update(2, 10, 5), T0).unwrap();
        let mut tighter = policy();
        tighter.policy_version = 2;
        tighter.deposit_cap = 7;
        engine
            .update_policy(SignedChannelPolicy::sign(tighter, &owner()).unwrap())
            .unwrap();
        assert_eq!(engine.commit(&next), Err(ChannelError::StalePrepared));
    }

    #[test]
    fn policy_updates_need_the_owner_and_keep_recorded_spend() {
        let mut engine = engine_with(policy(), ChannelLedger::default());
        sign(&mut engine, update(1, 100, 100), T0).unwrap();
        sign(&mut engine, update(2, 200, 100), T0).unwrap();

        let stranger = Ed25519KeyPair::from_seed_unchecked(&[0x99; 32]).unwrap();
        let mut forged = policy();
        forged.policy_version = 2;
        forged.owner_pubkey = stranger.public_key().as_ref().try_into().unwrap();
        assert_eq!(
            engine.update_policy(SignedChannelPolicy::sign(forged, &stranger).unwrap()),
            Err(ChannelError::PolicyIdentityMismatch)
        );
        let signed = SignedChannelPolicy::sign(policy(), &owner()).unwrap();
        assert_eq!(
            engine.update_policy(signed),
            Err(ChannelError::StalePolicyVersion { got: 1, current: 1 })
        );
        let mut tampered = signed.to_bytes();
        tampered[136] ^= 1;
        assert_eq!(
            SignedChannelPolicy::from_bytes(&tampered),
            Err(ChannelError::InvalidOwnerSignature)
        );
        assert_eq!(
            SignedChannelPolicy::from_bytes(&signed.to_bytes()),
            Ok(signed)
        );

        let mut longer = policy();
        longer.policy_version = 2;
        longer.window_secs = 86_400;
        engine
            .update_policy(SignedChannelPolicy::sign(longer, &owner()).unwrap())
            .unwrap();
        assert!(matches!(
            sign(&mut engine, update(3, 300, 100), T0 + 40_000),
            Err(ChannelError::VelocityExceeded { projected: 300, .. })
        ));
    }
}
