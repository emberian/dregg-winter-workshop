//! Session keys derived from one WebAuthn `prf` output: a monotonic `DRGCHN01` channel-state
//! signer, a blinded conversation-prefix HMAC indexer, and an AES-256-GCM memory + rollback-latched
//! session-snapshot vault (`DRGSNAP1`), all inside the module's linear memory.
//!
//! The 32-byte `prf` secret is the output of the authenticator's `hmac-secret` extension for a
//! fixed salt. It is deterministic for a credential, so a passkey synced through a keychain
//! yields the same bytes on every device, and nothing derived from it leaves the device:
//!
//! * `vault_key = HKDF-SHA256("", prf, "DRGCHN/VAULT/v1")` seals persistent memory episodes and
//!   structured versioned [`SessionSnapshot`]s (`DRGSNAP1`).
//! * `wrap_key = HKDF-SHA256("", prf, "DRGCHN/CHANWRAP/v1")` wraps the epoch's Ed25519 channel
//!   signing key `sk_chan` (generated *before* the tap so `pk_chan` can be committed inside the
//!   tap's own WebAuthn `delegation_challenge`).
//! * `kv_index_key = HKDF-SHA256("", prf, "DRGCHN/KV-INDEX/v1")` computes blinded deterministic
//!   conversation-prefix tags `HMAC-SHA256(kv_index_key, "DRGCHN/KV-PREFIX/v1" || prefix)` so a
//!   returning browser or second device matches cached KV prefill blocks without leaking prompts.
//! * `latch_key = HKDF-SHA256("", prf, "DRGCHN/SNAP-LATCH-KEY/v1")` authenticates compact
//!   `64`-byte [`SnapshotLatchAnchor`] high-water checkpoints modeled after `qsag-core`'s
//!   `BeltLatch` (`FsBeltWal::open_existing_at_least`), rejecting stale or equivocating
//!   `DRGSNAP1` snapshots even on the very first restore.
//! * `DRGCHN/STATE/v1` states are signed byte-for-byte as `dreggference-program`,
//!   `dreggference-node`, and `keygate` (`TAG_SIGN_CHANNEL_STATE = 4`) expect:
//!   `15 B domain || channel (32) || seq (8 LE) || cum_fee (8 LE) || mmr_root (32) || receipt_leaf (32)`.

use std::collections::BTreeMap;

use aes_gcm::aead::{Aead, KeyInit, Payload};
use aes_gcm::{Aes256Gcm, Nonce};
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use panzk_passkey::Zeroizing;
pub use panzk_passkey::delegation::{
    ChannelDelegationScope, ChannelVoucherPayload, DELEGATE_DOMAIN, KEY_COMMIT_DOMAIN, STATE_DOMAIN,
    STATE_MESSAGE_LEN, blinded_key_commitment, channel_key_commitment, delegation_challenge,
    derive_commitment_blind,
};

pub const VAULT_INFO: &[u8] = b"DRGCHN/VAULT/v1";
pub const WRAP_INFO: &[u8] = b"DRGCHN/CHANWRAP/v1";
pub const KV_INDEX_INFO: &[u8] = b"DRGCHN/KV-INDEX/v1";
pub const KV_PREFIX_DOMAIN: &[u8] = b"DRGCHN/KV-PREFIX/v1";
pub const SNAPSHOT_LATCH_INFO: &[u8] = b"DRGCHN/SNAP-LATCH-KEY/v1";
pub const SNAPSHOT_LATCH_DOMAIN: &[u8] = b"DRGCHN/SNAP-LATCH/v1";

pub const SNAPSHOT_MAGIC: &[u8; 8] = b"DRGSNAP1";
pub const SNAPSHOT_VERSION: u8 = 1;
pub const SNAPSHOT_AAD_DOMAIN: &[u8] = b"DRGCHN/SNAPSHOT-AAD/v1";

pub const MAX_STEERING_COORDS: usize = 4096;
pub const MAX_STEERING_LABEL_BYTES: usize = 256;
pub const MAX_CHANNEL_CHECKPOINTS: usize = 256;
pub const MAX_KV_INDEX_ENTRIES: usize = 256;
pub const MAX_SNAPSHOT_NOTE_BYTES: usize = 65_536;
pub const CHECKPOINT_ENCODED_LEN: usize = 32 + 8 + 8 + 32 + 32 + 64;
pub const KV_ENTRY_ENCODED_LEN: usize = 32 + 8 + 4 + 32;
pub const SNAPSHOT_LATCH_ANCHOR_LEN: usize = 8 + 8 + 8 + 8 + 32;

const VAULT_BLOB_MIN: usize = 12 + 16;

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn hmac_sha256(key: &[u8], msg: &[u8]) -> [u8; 32] {
    let mut k = Zeroizing::new([0u8; 64]);
    if key.len() > 64 {
        k[..32].copy_from_slice(&sha256(key));
    } else {
        k[..key.len()].copy_from_slice(key);
    }
    let mut inner = Zeroizing::new(Vec::with_capacity(64 + msg.len()));
    inner.extend(k.iter().map(|&b| b ^ 0x36));
    inner.extend_from_slice(msg);
    let inner_hash = sha256(&inner);
    let mut outer = Zeroizing::new(Vec::with_capacity(64 + 32));
    outer.extend(k.iter().map(|&b| b ^ 0x5c));
    outer.extend_from_slice(&inner_hash);
    sha256(&outer)
}

/// HKDF-SHA256 (RFC 5869) with one output block of 32 bytes.
pub fn hkdf32(salt: &[u8], ikm: &[u8], info: &[u8]) -> [u8; 32] {
    let prk = Zeroizing::new(hmac_sha256(salt, ikm));
    let mut t = Vec::with_capacity(info.len() + 1);
    t.extend_from_slice(info);
    t.push(1);
    hmac_sha256(&*prk, &t)
}

/// The 127-byte `DRGCHN/STATE/v1` message both channel parties sign.
pub fn state_message(
    channel: &[u8; 32],
    seq: u64,
    cum_fee: u64,
    mmr_root: &[u8; 32],
    receipt_leaf: &[u8; 32],
) -> [u8; STATE_MESSAGE_LEN] {
    ChannelVoucherPayload {
        channel: *channel,
        seq,
        cum_fee,
        mmr_root: *mmr_root,
        receipt_leaf: *receipt_leaf,
    }
    .encode()
}

/// Monotonic high-water latch anchor for `DRGSNAP1` snapshots (`64` bytes encoded), modeled after
/// `qsag-core`'s `BeltLatch` (`LedgerCheckpoint` / `FsBeltWal::open_existing_at_least`).
///
/// Retaining this anchor outside the untrusted snapshot blob store ensures that even the *very
/// first* `snapshot_open` after a vault restore unconditionally rejects stale snapshots below
/// `(epoch, revision, checkpoint_seq, checkpoint_cum_fee)` as well as equivocating snapshots at
/// the exact anchored revision with a mismatched MAC tag.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SnapshotLatchAnchor {
    pub epoch: u64,
    pub revision: u64,
    pub checkpoint_seq: u64,
    pub checkpoint_cum_fee: u64,
    pub tag: [u8; 32],
}

impl SnapshotLatchAnchor {
    pub fn encode(&self) -> [u8; SNAPSHOT_LATCH_ANCHOR_LEN] {
        let mut out = [0u8; SNAPSHOT_LATCH_ANCHOR_LEN];
        out[0..8].copy_from_slice(&self.epoch.to_le_bytes());
        out[8..16].copy_from_slice(&self.revision.to_le_bytes());
        out[16..24].copy_from_slice(&self.checkpoint_seq.to_le_bytes());
        out[24..32].copy_from_slice(&self.checkpoint_cum_fee.to_le_bytes());
        out[32..64].copy_from_slice(&self.tag);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != SNAPSHOT_LATCH_ANCHOR_LEN {
            return None;
        }
        Some(Self {
            epoch: u64::from_le_bytes(bytes[0..8].try_into().ok()?),
            revision: u64::from_le_bytes(bytes[8..16].try_into().ok()?),
            checkpoint_seq: u64::from_le_bytes(bytes[16..24].try_into().ok()?),
            checkpoint_cum_fee: u64::from_le_bytes(bytes[24..32].try_into().ok()?),
            tag: bytes[32..64].try_into().ok()?,
        })
    }

    /// Ordering key `(epoch, revision, checkpoint_seq, checkpoint_cum_fee)` for monotonic ratchets.
    pub const fn water_mark(&self) -> (u64, u64, u64, u64) {
        (self.epoch, self.revision, self.checkpoint_seq, self.checkpoint_cum_fee)
    }
}

/// Monotonic `DRGCHN01` payment-channel recovery checkpoint (`176` bytes encoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChannelCheckpoint {
    pub channel_pda: [u8; 32],
    pub seq: u64,
    pub cum_fee: u64,
    pub mmr_root: [u8; 32],
    pub receipt_leaf: [u8; 32],
    pub user_sig: [u8; 64],
}

impl ChannelCheckpoint {
    pub fn encode(&self) -> [u8; CHECKPOINT_ENCODED_LEN] {
        let mut out = [0u8; CHECKPOINT_ENCODED_LEN];
        out[0..32].copy_from_slice(&self.channel_pda);
        out[32..40].copy_from_slice(&self.seq.to_le_bytes());
        out[40..48].copy_from_slice(&self.cum_fee.to_le_bytes());
        out[48..80].copy_from_slice(&self.mmr_root);
        out[80..112].copy_from_slice(&self.receipt_leaf);
        out[112..176].copy_from_slice(&self.user_sig);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != CHECKPOINT_ENCODED_LEN {
            return None;
        }
        Some(Self {
            channel_pda: bytes[0..32].try_into().ok()?,
            seq: u64::from_le_bytes(bytes[32..40].try_into().ok()?),
            cum_fee: u64::from_le_bytes(bytes[40..48].try_into().ok()?),
            mmr_root: bytes[48..80].try_into().ok()?,
            receipt_leaf: bytes[80..112].try_into().ok()?,
            user_sig: bytes[112..176].try_into().ok()?,
        })
    }
}

/// Private residual-stream steering vector sealed inside the `prf` vault (`Q8.7` quantized `i16`
/// coordinates + target layer index + signed milli-gain).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SteeringVector {
    pub layer_idx: u16,
    pub scale_milli: i32,
    pub label: String,
    pub coords_q7: Vec<i16>,
}

/// Blinded conversation-prefix KV-cache entry (`76` bytes encoded).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KvPrefixEntry {
    pub prefix_hmac: [u8; 32],
    pub model_id: u64,
    pub token_count: u32,
    pub kv_commitment: [u8; 32],
}

impl KvPrefixEntry {
    pub fn encode(&self) -> [u8; KV_ENTRY_ENCODED_LEN] {
        let mut out = [0u8; KV_ENTRY_ENCODED_LEN];
        out[0..32].copy_from_slice(&self.prefix_hmac);
        out[32..40].copy_from_slice(&self.model_id.to_le_bytes());
        out[40..44].copy_from_slice(&self.token_count.to_le_bytes());
        out[44..76].copy_from_slice(&self.kv_commitment);
        out
    }

    pub fn decode(bytes: &[u8]) -> Option<Self> {
        if bytes.len() != KV_ENTRY_ENCODED_LEN {
            return None;
        }
        Some(Self {
            prefix_hmac: bytes[0..32].try_into().ok()?,
            model_id: u64::from_le_bytes(bytes[32..40].try_into().ok()?),
            token_count: u32::from_le_bytes(bytes[40..44].try_into().ok()?),
            kv_commitment: bytes[44..76].try_into().ok()?,
        })
    }
}

/// Structured versioned session snapshot (`DRGSNAP1` v1) sealed in the `WebAuthn prf` vault.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SessionSnapshot {
    pub epoch: u64,
    pub revision: u64,
    pub checkpoints: BTreeMap<[u8; 32], ChannelCheckpoint>,
    pub active_channel: Option<[u8; 32]>,
    pub steering: Option<SteeringVector>,
    pub kv_entries: Vec<KvPrefixEntry>,
    pub note: String,
}

fn take_exact<'a>(rest: &mut &'a [u8], n: usize, what: &str) -> Result<&'a [u8], String> {
    if rest.len() < n {
        return Err(format!("snapshot truncated in {what}"));
    }
    let (head, tail) = rest.split_at(n);
    *rest = tail;
    Ok(head)
}

impl SessionSnapshot {
    /// Active channel's monotonic checkpoint, if any.
    pub fn checkpoint(&self) -> Option<&ChannelCheckpoint> {
        self.active_channel.and_then(|ch| self.checkpoints.get(&ch))
    }

    /// Latest monotonic checkpoint recorded for `channel`, if any.
    pub fn channel_checkpoint(&self, channel: &[u8; 32]) -> Option<&ChannelCheckpoint> {
        self.checkpoints.get(channel)
    }

    /// Checked aggregate `(sum_seq, sum_cum_fee)` progress across all tracked channels.
    pub fn aggregate_channel_progress(&self) -> Result<(u64, u64), String> {
        let mut sum_seq = 0u64;
        let mut sum_fee = 0u64;
        for cp in self.checkpoints.values() {
            sum_seq = sum_seq
                .checked_add(cp.seq)
                .ok_or_else(|| "aggregate channel checkpoint seq overflow".to_string())?;
            sum_fee = sum_fee
                .checked_add(cp.cum_fee)
                .ok_or_else(|| "aggregate channel checkpoint cum_fee overflow".to_string())?;
        }
        Ok((sum_seq, sum_fee))
    }

    pub fn encode(&self) -> Result<Vec<u8>, String> {
        if self.revision == 0 {
            return Err("snapshot revision must be >= 1".into());
        }
        if self.checkpoints.len() > MAX_CHANNEL_CHECKPOINTS {
            return Err(format!("checkpoints exceeds {MAX_CHANNEL_CHECKPOINTS}"));
        }
        if self.kv_entries.len() > MAX_KV_INDEX_ENTRIES {
            return Err(format!("kv_entries exceeds {MAX_KV_INDEX_ENTRIES}"));
        }
        if self.note.len() > MAX_SNAPSHOT_NOTE_BYTES {
            return Err(format!("snapshot note exceeds {MAX_SNAPSHOT_NOTE_BYTES} bytes"));
        }
        match self.active_channel {
            None => {
                if !self.checkpoints.is_empty() {
                    return Err("active_channel must be set when checkpoints is non-empty".into());
                }
            }
            Some(active) => {
                if !self.checkpoints.contains_key(&active) {
                    return Err("active_channel does not reference a present checkpoint".into());
                }
            }
        }
        let _ = self.aggregate_channel_progress()?;
        let mut out = Vec::with_capacity(
            64 + self.checkpoints.len() * CHECKPOINT_ENCODED_LEN
                + self.kv_entries.len() * KV_ENTRY_ENCODED_LEN
                + self.note.len(),
        );
        out.extend_from_slice(SNAPSHOT_MAGIC);
        out.push(SNAPSHOT_VERSION);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.revision.to_le_bytes());
        out.extend_from_slice(&(self.checkpoints.len() as u16).to_le_bytes());
        for (ch, cp) in &self.checkpoints {
            if *ch == [0u8; 32] || cp.channel_pda != *ch {
                return Err("channel checkpoint key must match non-zero channel_pda".into());
            }
            if cp.seq == 0 {
                return Err("channel checkpoint seq must be >= 1".into());
            }
            out.extend_from_slice(&cp.encode());
        }
        match self.active_channel {
            None => out.push(0),
            Some(ch) => {
                out.push(1);
                out.extend_from_slice(&ch);
            }
        }
        match &self.steering {
            None => out.push(0),
            Some(st) => {
                if st.coords_q7.is_empty() || st.coords_q7.len() > MAX_STEERING_COORDS {
                    return Err(format!("steering coords length must be in 1..={MAX_STEERING_COORDS}"));
                }
                if st.label.len() > MAX_STEERING_LABEL_BYTES {
                    return Err(format!("steering label exceeds {MAX_STEERING_LABEL_BYTES} bytes"));
                }
                out.push(1);
                out.extend_from_slice(&st.layer_idx.to_le_bytes());
                out.extend_from_slice(&st.scale_milli.to_le_bytes());
                out.extend_from_slice(&(st.label.len() as u16).to_le_bytes());
                out.extend_from_slice(st.label.as_bytes());
                out.extend_from_slice(&(st.coords_q7.len() as u16).to_le_bytes());
                for &c in &st.coords_q7 {
                    out.extend_from_slice(&c.to_le_bytes());
                }
            }
        }
        out.extend_from_slice(&(self.kv_entries.len() as u16).to_le_bytes());
        for entry in &self.kv_entries {
            out.extend_from_slice(&entry.encode());
        }
        out.extend_from_slice(&(self.note.len() as u32).to_le_bytes());
        out.extend_from_slice(self.note.as_bytes());
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        let mut rest = bytes;
        if take_exact(&mut rest, 8, "magic")? != SNAPSHOT_MAGIC {
            return Err("invalid DRGSNAP1 snapshot magic".into());
        }
        let ver = take_exact(&mut rest, 1, "version")?[0];
        if ver != SNAPSHOT_VERSION {
            return Err(format!("unsupported DRGSNAP1 version {ver}"));
        }
        let epoch = u64::from_le_bytes(take_exact(&mut rest, 8, "epoch")?.try_into().unwrap());
        let revision = u64::from_le_bytes(take_exact(&mut rest, 8, "revision")?.try_into().unwrap());
        if revision == 0 {
            return Err("snapshot revision must be >= 1".into());
        }
        let cp_count = u16::from_le_bytes(take_exact(&mut rest, 2, "checkpoint_count")?.try_into().unwrap()) as usize;
        if cp_count > MAX_CHANNEL_CHECKPOINTS {
            return Err("checkpoints count exceeds bound".into());
        }
        let mut checkpoints = BTreeMap::new();
        let mut prev_channel: Option<[u8; 32]> = None;
        for _ in 0..cp_count {
            let raw = take_exact(&mut rest, CHECKPOINT_ENCODED_LEN, "checkpoint")?;
            let cp = ChannelCheckpoint::decode(raw).ok_or("malformed checkpoint")?;
            if cp.channel_pda == [0u8; 32] {
                return Err("snapshot checkpoint channel_pda must be non-zero".into());
            }
            if cp.seq == 0 {
                return Err("snapshot checkpoint seq must be >= 1".into());
            }
            if let Some(prev) = prev_channel {
                if cp.channel_pda <= prev {
                    return Err("non-canonical or duplicate checkpoint channel ordering".into());
                }
            }
            prev_channel = Some(cp.channel_pda);
            checkpoints.insert(cp.channel_pda, cp);
        }
        let active_channel = match take_exact(&mut rest, 1, "has_active_channel")?[0] {
            0 => {
                if !checkpoints.is_empty() {
                    return Err("missing active_channel for non-empty checkpoints".into());
                }
                None
            }
            1 => {
                let ch: [u8; 32] = take_exact(&mut rest, 32, "active_channel")?.try_into().unwrap();
                if !checkpoints.contains_key(&ch) {
                    return Err("snapshot active_channel is not present in checkpoints".into());
                }
                Some(ch)
            }
            tag => return Err(format!("non-canonical has_active_channel tag {tag}")),
        };
        let steering = match take_exact(&mut rest, 1, "has_steering")?[0] {
            0 => None,
            1 => {
                let layer_idx = u16::from_le_bytes(take_exact(&mut rest, 2, "layer_idx")?.try_into().unwrap());
                let scale_milli = i32::from_le_bytes(take_exact(&mut rest, 4, "scale_milli")?.try_into().unwrap());
                let label_len = u16::from_le_bytes(take_exact(&mut rest, 2, "label_len")?.try_into().unwrap()) as usize;
                if label_len > MAX_STEERING_LABEL_BYTES {
                    return Err("steering label exceeds bound".into());
                }
                let label = String::from_utf8(take_exact(&mut rest, label_len, "label")?.to_vec())
                    .map_err(|_| "steering label is not UTF-8".to_string())?;
                let coords_len = u16::from_le_bytes(take_exact(&mut rest, 2, "coords_len")?.try_into().unwrap()) as usize;
                if coords_len == 0 || coords_len > MAX_STEERING_COORDS {
                    return Err("steering coords length outside 1..=4096".into());
                }
                let raw_coords = take_exact(&mut rest, 2 * coords_len, "coords_q7")?;
                let coords_q7: Vec<i16> = raw_coords
                    .chunks_exact(2)
                    .map(|c| i16::from_le_bytes([c[0], c[1]]))
                    .collect();
                Some(SteeringVector { layer_idx, scale_milli, label, coords_q7 })
            }
            tag => return Err(format!("non-canonical has_steering tag {tag}")),
        };
        let kv_count = u16::from_le_bytes(take_exact(&mut rest, 2, "kv_count")?.try_into().unwrap()) as usize;
        if kv_count > MAX_KV_INDEX_ENTRIES {
            return Err("kv_entries count exceeds bound".into());
        }
        let mut kv_entries = Vec::with_capacity(kv_count);
        for _ in 0..kv_count {
            let raw = take_exact(&mut rest, KV_ENTRY_ENCODED_LEN, "kv_entry")?;
            kv_entries.push(KvPrefixEntry::decode(raw).ok_or("malformed kv_entry")?);
        }
        let note_len = u32::from_le_bytes(take_exact(&mut rest, 4, "note_len")?.try_into().unwrap()) as usize;
        if note_len > MAX_SNAPSHOT_NOTE_BYTES {
            return Err("snapshot note exceeds bound".into());
        }
        let note = String::from_utf8(take_exact(&mut rest, note_len, "note")?.to_vec())
            .map_err(|_| "snapshot note is not UTF-8".to_string())?;
        if !rest.is_empty() {
            return Err("trailing bytes after DRGSNAP1 snapshot".into());
        }
        let snap = Self {
            epoch,
            revision,
            checkpoints,
            active_channel,
            steering,
            kv_entries,
            note,
        };
        let _ = snap.aggregate_channel_progress()?;
        Ok(snap)
    }
}

/// One open passkey-delegated session with per-channel monotonic voucher tracking and a
/// `BeltLatch`-modeled high-water anchor preventing `DRGSNAP1` rollback across restores.
pub struct Session {
    pub epoch: u64,
    key: SigningKey,
    vault_key: Option<Zeroizing<[u8; 32]>>,
    kv_index_key: Option<Zeroizing<[u8; 32]>>,
    latch_key: Option<Zeroizing<[u8; 32]>>,
    checkpoints: BTreeMap<[u8; 32], ChannelCheckpoint>,
    active_channel: Option<[u8; 32]>,
    revision: u64,
    latch_anchor: Option<SnapshotLatchAnchor>,
    /// Set when restored under a same-epoch [`SnapshotLatchAnchor`] until `snapshot_open` verifies
    /// a snapshot at or above the committed anchor (blocking any premature signing or sealing).
    awaiting_anchor_sync: bool,
    /// Set when restored via [`Self::restore_genesis`] without a same-epoch [`SnapshotLatchAnchor`];
    /// refuses opening any `DRGSNAP1` snapshot with `revision > 1` so an unanchored reload can
    /// never roll an advanced session back to an intermediate revision.
    unanchored_genesis: bool,
}

impl Drop for Session {
    fn drop(&mut self) {
        // Overwrite SigningKey bytes with zeros when dropping the session.
        self.key = SigningKey::from_bytes(&[0u8; 32]);
    }
}

impl Session {
    /// A fresh epoch key from 32 bytes of host randomness.
    pub fn new(epoch: u64, seed: [u8; 32]) -> Self {
        let seed = Zeroizing::new(seed);
        Self {
            epoch,
            key: SigningKey::from_bytes(&*seed),
            vault_key: None,
            kv_index_key: None,
            latch_key: None,
            checkpoints: BTreeMap::new(),
            active_channel: None,
            revision: 0,
            latch_anchor: None,
            awaiting_anchor_sync: false,
            unanchored_genesis: false,
        }
    }

    pub fn public(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    /// Channel-scoped `DRGDEL02` WebAuthn delegation challenge for `(self.public(), self.epoch, scope)`.
    pub fn challenge(&self, scope: &ChannelDelegationScope) -> [u8; 32] {
        delegation_challenge(&self.public(), self.epoch, scope)
    }

    /// Active channel's latest monotonic checkpoint, if any.
    pub fn checkpoint(&self) -> Option<&ChannelCheckpoint> {
        self.active_channel.and_then(|ch| self.checkpoints.get(&ch))
    }

    /// Currently active channel identifier, if any.
    pub fn active_channel(&self) -> Option<[u8; 32]> {
        self.active_channel
    }

    /// All recorded monotonic channel checkpoints in this session.
    pub fn checkpoints(&self) -> &BTreeMap<[u8; 32], ChannelCheckpoint> {
        &self.checkpoints
    }

    /// Latest monotonic checkpoint recorded for `channel`, if any.
    pub fn channel_checkpoint(&self, channel: &[u8; 32]) -> Option<&ChannelCheckpoint> {
        self.checkpoints.get(channel)
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    /// Current committed `DRGSNAP1` high-water latch anchor, if any snapshot has been sealed or
    /// opened (or installed via [`Self::restore_at_least`] / [`Self::enforce_latch_anchor`]).
    pub fn latch_anchor(&self) -> Option<SnapshotLatchAnchor> {
        self.latch_anchor
    }

    /// Whether this session was restored against an external same-epoch high-water anchor and
    /// still requires `snapshot_open` to catch up before signing or sealing.
    pub fn is_awaiting_anchor_sync(&self) -> bool {
        self.awaiting_anchor_sync
    }

    /// Derive `vault_key`, `kv_index_key`, `latch_key`, and `wrap_key` from the tap's `prf`
    /// output and wrap the channel key for later taps. Returns `nonce (12) || ciphertext (32) || tag (16)`.
    pub fn open(&mut self, prf: &[u8; 32], nonce: [u8; 12]) -> Vec<u8> {
        self.vault_key = Some(Zeroizing::new(hkdf32(b"", prf, VAULT_INFO)));
        self.kv_index_key = Some(Zeroizing::new(hkdf32(b"", prf, KV_INDEX_INFO)));
        self.latch_key = Some(Zeroizing::new(hkdf32(b"", prf, SNAPSHOT_LATCH_INFO)));
        let wrap = Zeroizing::new(hkdf32(b"", prf, WRAP_INFO));
        let aad = self.wrap_aad();
        let sk_bytes = Zeroizing::new(self.key.to_bytes());
        seal(&*wrap, nonce, &aad, &*sk_bytes)
    }

    fn wrap_aad(&self) -> Vec<u8> {
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&self.epoch.to_le_bytes());
        aad.extend_from_slice(&self.public());
        aad
    }

    fn snapshot_aad(&self) -> Vec<u8> {
        let mut aad = SNAPSHOT_AAD_DOMAIN.to_vec();
        aad.extend_from_slice(&self.epoch.to_le_bytes());
        aad.extend_from_slice(&self.public());
        aad
    }

    fn compute_latch_anchor(
        &self,
        snap: &SessionSnapshot,
        encoded_plaintext: &[u8],
    ) -> Result<SnapshotLatchAnchor, String> {
        let lk = self
            .latch_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let (cp_seq, cp_cum_fee) = snap.aggregate_channel_progress()?;
        let digest = sha256(encoded_plaintext);
        let mut msg = Vec::with_capacity(SNAPSHOT_LATCH_DOMAIN.len() + 8 + 32 + 8 + 8 + 8 + 32);
        msg.extend_from_slice(SNAPSHOT_LATCH_DOMAIN);
        msg.extend_from_slice(&snap.epoch.to_le_bytes());
        msg.extend_from_slice(&self.public());
        msg.extend_from_slice(&snap.revision.to_le_bytes());
        msg.extend_from_slice(&cp_seq.to_le_bytes());
        msg.extend_from_slice(&cp_cum_fee.to_le_bytes());
        msg.extend_from_slice(&digest);
        let tag = hmac_sha256(&**lk, &msg);
        Ok(SnapshotLatchAnchor {
            epoch: snap.epoch,
            revision: snap.revision,
            checkpoint_seq: cp_seq,
            checkpoint_cum_fee: cp_cum_fee,
            tag,
        })
    }

    fn restore_raw(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
        unanchored_genesis: bool,
    ) -> Option<Self> {
        let wrap = Zeroizing::new(hkdf32(b"", prf, WRAP_INFO));
        let mut aad = b"DRGCHN/CHANWRAP-AAD/v1".to_vec();
        aad.extend_from_slice(&epoch.to_le_bytes());
        aad.extend_from_slice(pk_chan);
        let raw_pt = Zeroizing::new(open(&*wrap, &aad, wrapped)?);
        let sk: Zeroizing<[u8; 32]> = Zeroizing::new(raw_pt.as_slice().try_into().ok()?);
        let key = SigningKey::from_bytes(&*sk);
        (key.verifying_key().to_bytes() == *pk_chan).then(|| Self {
            epoch,
            key,
            vault_key: Some(Zeroizing::new(hkdf32(b"", prf, VAULT_INFO))),
            kv_index_key: Some(Zeroizing::new(hkdf32(b"", prf, KV_INDEX_INFO))),
            latch_key: Some(Zeroizing::new(hkdf32(b"", prf, SNAPSHOT_LATCH_INFO))),
            checkpoints: BTreeMap::new(),
            active_channel: None,
            revision: 0,
            latch_anchor: None,
            awaiting_anchor_sync: false,
            unanchored_genesis,
        })
    }

    /// Recover a fresh unsealed genesis session from a wrapped key (before any `DRGSNAP1` snapshot
    /// beyond `revision == 1` exists). Any session restored via `restore_genesis` unconditionally
    /// refuses [`Self::snapshot_open`] for `revision > 1`; callers reopening a snapshotted session
    /// MUST pass the persisted [`SnapshotLatchAnchor`] to [`Self::restore_at_least`].
    pub fn restore_genesis(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
    ) -> Option<Self> {
        Self::restore_raw(prf, epoch, pk_chan, wrapped, true)
    }

    /// Recover a session from a wrapped key while enforcing an externally retained monotonic
    /// [`SnapshotLatchAnchor`] (modeled after `qsag-core`'s `FsBeltWal::open_existing_at_least`).
    ///
    /// * Rejects epoch rollback (`epoch < min_anchor.epoch`) immediately.
    /// * When `epoch == min_anchor.epoch`, latches the restored session so that:
    ///   - signing or sealing is refused until `snapshot_open` authenticates a snapshot at or
    ///     above `min_anchor`;
    ///   - the very first `snapshot_open` rejects any snapshot with `revision < min_anchor.revision`,
    ///     aggregate `seq < min_anchor.checkpoint_seq`, aggregate `cum_fee < min_anchor.checkpoint_cum_fee`,
    ///     or an equivocating snapshot at `revision == min_anchor.revision` with `tag != min_anchor.tag`.
    pub fn restore_at_least(
        prf: &[u8; 32],
        epoch: u64,
        pk_chan: &[u8; 32],
        wrapped: &[u8],
        min_anchor: SnapshotLatchAnchor,
    ) -> Result<Self, String> {
        let mut sess = Self::restore_raw(prf, epoch, pk_chan, wrapped, true)
            .ok_or_else(|| "the wrapped channel key does not authenticate".to_string())?;
        sess.enforce_latch_anchor(min_anchor)?;
        Ok(sess)
    }

    /// Monotonically install or raise a committed [`SnapshotLatchAnchor`] floor on this session.
    /// Never lowers an existing floor; rejects zero-revision anchors and epoch rollback
    /// (`min_anchor.epoch > self.epoch`).
    pub fn enforce_latch_anchor(&mut self, min_anchor: SnapshotLatchAnchor) -> Result<(), String> {
        if min_anchor.revision == 0 {
            return Err("invalid zero-revision DRGSNAP1 latch anchor".into());
        }
        if min_anchor.epoch > self.epoch {
            return Err(format!(
                "DRGSNAP1 epoch rollback refused: session epoch {} < committed latch epoch {}",
                self.epoch, min_anchor.epoch
            ));
        }
        if min_anchor.epoch == self.epoch {
            self.unanchored_genesis = false;
        }
        if let Some(cur) = self.latch_anchor {
            if min_anchor.water_mark() < cur.water_mark() {
                return Ok(());
            }
            if min_anchor.water_mark() == cur.water_mark() && !ct_eq_32(&min_anchor.tag, &cur.tag) {
                return Err("conflicting DRGSNAP1 latch anchor at equal water mark".into());
            }
        }
        self.latch_anchor = Some(min_anchor);
        if min_anchor.epoch == self.epoch && self.revision < min_anchor.revision {
            self.awaiting_anchor_sync = true;
        }
        Ok(())
    }

    fn sign_state_raw(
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

    /// Monotonic `DRGCHN/STATE/v1` signer (alias for [`Self::sign_tracked_state`]). There is no
    /// stateless signing bypass on `Session`.
    pub fn sign_state(
        &mut self,
        channel: &[u8; 32],
        seq: u64,
        cum_fee: u64,
        mmr_root: &[u8; 32],
        receipt_leaf: &[u8; 32],
    ) -> Result<([u8; STATE_MESSAGE_LEN], [u8; 64]), String> {
        self.sign_tracked_state(channel, seq, cum_fee, mmr_root, receipt_leaf)
    }

    /// Strict monotonic per-channel `DRGCHN/STATE/v1` signer:
    /// * refuses signing while awaiting recovery against a committed `DRGSNAP1` high-water latch;
    /// * enforces `channel != 0` and `seq >= 1`;
    /// * refuses sequence rollback (`seq <= prev.seq`) or cumulative-fee regression
    ///   (`cum_fee < prev.cum_fee`) independently for EVERY channel ever signed or restored in
    ///   this session (switching channels cannot wipe an earlier channel's high-water mark).
    pub fn sign_tracked_state(
        &mut self,
        channel: &[u8; 32],
        seq: u64,
        cum_fee: u64,
        mmr_root: &[u8; 32],
        receipt_leaf: &[u8; 32],
    ) -> Result<([u8; STATE_MESSAGE_LEN], [u8; 64]), String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before signing"
                    .into(),
            );
        }
        if *channel == [0u8; 32] {
            return Err("DRGCHN01 channel id must be non-zero".into());
        }
        if seq == 0 {
            return Err("DRGCHN01 state seq must be >= 1".into());
        }
        if let Some(prev) = self.checkpoints.get(channel) {
            if seq <= prev.seq {
                return Err(format!(
                    "DRGCHN01 sequence rollback refused: seq {seq} <= recovered/last seq {}",
                    prev.seq
                ));
            }
            if cum_fee < prev.cum_fee {
                return Err(format!(
                    "DRGCHN01 fee regression refused: cum_fee {cum_fee} < recovered/last cum_fee {}",
                    prev.cum_fee
                ));
            }
        }
        let (msg, sig) = self.sign_state_raw(channel, seq, cum_fee, mmr_root, receipt_leaf);
        let cp = ChannelCheckpoint {
            channel_pda: *channel,
            seq,
            cum_fee,
            mmr_root: *mmr_root,
            receipt_leaf: *receipt_leaf,
            user_sig: sig,
        };
        self.checkpoints.insert(*channel, cp);
        self.active_channel = Some(*channel);
        Ok((msg, sig))
    }

    /// Compute a blinded deterministic HMAC tag for a conversation prefix so cached KV blocks can
    /// be indexed and recovered across devices without exposing plaintext prompts.
    pub fn kv_prefix_tag(&self, prefix_bytes: &[u8]) -> Option<[u8; 32]> {
        let key = self.kv_index_key.as_ref()?;
        let mut msg = Vec::with_capacity(KV_PREFIX_DOMAIN.len() + prefix_bytes.len());
        msg.extend_from_slice(KV_PREFIX_DOMAIN);
        msg.extend_from_slice(prefix_bytes);
        Some(hmac_sha256(&**key, &msg))
    }

    /// Seal a structured versioned [`SessionSnapshot`] (`DRGSNAP1`) carrying all recorded per-channel
    /// monotonic `DRGCHN01` checkpoints (plus `active_channel`), private residual-steering vector,
    /// and blinded KV prefix index, and advance the authenticated [`SnapshotLatchAnchor`].
    pub fn snapshot_seal(
        &mut self,
        nonce: [u8; 12],
        steering: Option<SteeringVector>,
        kv_entries: Vec<KvPrefixEntry>,
        note: String,
    ) -> Result<Vec<u8>, String> {
        if self.awaiting_anchor_sync {
            return Err(
                "DRGSNAP1 recovery latch armed: open a snapshot at or above the committed high-water anchor before sealing"
                    .into(),
            );
        }
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let next_rev = self.revision.checked_add(1).ok_or("snapshot revision overflow")?;
        let snap = SessionSnapshot {
            epoch: self.epoch,
            revision: next_rev,
            checkpoints: self.checkpoints.clone(),
            active_channel: self.active_channel,
            steering,
            kv_entries,
            note,
        };
        let encoded = Zeroizing::new(snap.encode()?);
        let anchor = self.compute_latch_anchor(&snap, &encoded)?;
        let aad = self.snapshot_aad();
        let blob = seal(&**vk, nonce, &aad, &encoded);
        self.revision = next_rev;
        self.latch_anchor = Some(anchor);
        Ok(blob)
    }

    /// Decrypt, authenticate, and validate a [`SessionSnapshot`] (`DRGSNAP1`), enforcing:
    /// * AEAD authentication under `(epoch, pk_chan)`;
    /// * unanchored genesis restriction (refusing `revision > 1` when restored via
    ///   [`Self::restore_genesis`] without a same-epoch [`SnapshotLatchAnchor`]);
    /// * strict monotonic high-water latch enforcement against `self.latch_anchor` and
    ///   `self.revision` (rejecting stale snapshots below the committed revision/seq/cum_fee AND
    ///   equivocating snapshots at equal revision with mismatched MAC tags);
    /// * strict RFC 8032 Ed25519 verification of EVERY embedded `DRGCHN01` channel checkpoint under
    ///   `self.public()` and per-channel anti-rollback enforcement across all channels.
    pub fn snapshot_open(&mut self, blob: &[u8]) -> Result<SessionSnapshot, String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore_anchored first".to_string())?;
        let aad = self.snapshot_aad();
        let pt = Zeroizing::new(
            open(&**vk, &aad, blob).ok_or_else(|| "snapshot ciphertext did not authenticate".to_string())?,
        );
        let snap = SessionSnapshot::decode(&pt)?;
        if snap.epoch != self.epoch {
            return Err("snapshot epoch does not match open session".into());
        }
        if self.unanchored_genesis && snap.revision > 1 {
            return Err(format!(
                "unanchored genesis restore refuses DRGSNAP1 snapshot revision {} > 1; restore with SnapshotLatchAnchor",
                snap.revision
            ));
        }
        let (snap_seq, snap_cum_fee) = snap.aggregate_channel_progress()?;
        let cand_anchor = self.compute_latch_anchor(&snap, &pt)?;

        // High-water BeltLatch rollback and equivocation gate (enforced even on the first open after restore).
        if let Some(cur) = self.latch_anchor {
            if snap.epoch < cur.epoch {
                return Err(format!(
                    "stale DRGSNAP1 snapshot epoch {} below committed latch epoch {}",
                    snap.epoch, cur.epoch
                ));
            }
            if snap.epoch == cur.epoch {
                if snap.revision < cur.revision {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot revision {} below committed latch revision {}",
                        snap.revision, cur.revision
                    ));
                }
                if snap.revision == cur.revision && !ct_eq_32(&cand_anchor.tag, &cur.tag) {
                    return Err(
                        "equivocating DRGSNAP1 snapshot at anchored revision: digest/tag mismatch"
                            .into(),
                    );
                }
                if cur.checkpoint_seq > 0 && snap.checkpoints.is_empty() {
                    return Err(
                        "stale DRGSNAP1 snapshot stripped committed channel checkpoint".into(),
                    );
                }
                if snap_seq < cur.checkpoint_seq {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot checkpoint seq {} below committed latch seq {}",
                        snap_seq, cur.checkpoint_seq
                    ));
                }
                if snap_cum_fee < cur.checkpoint_cum_fee {
                    return Err(format!(
                        "stale DRGSNAP1 snapshot cum_fee {} below committed latch cum_fee {}",
                        snap_cum_fee, cur.checkpoint_cum_fee
                    ));
                }
            }
        }
        if snap.revision < self.revision {
            return Err(format!(
                "stale DRGSNAP1 snapshot revision {} below active session revision {}",
                snap.revision, self.revision
            ));
        }

        // Validate monotonic consistency against all already-tracked channels BEFORE mutating state.
        for (ch, cur) in &self.checkpoints {
            let Some(cp) = snap.checkpoints.get(ch) else {
                return Err(
                    "stale DRGSNAP1 snapshot missing checkpoint for active channel session".into(),
                );
            };
            if cp.seq < cur.seq {
                return Err("stale snapshot checkpoint seq below active session".into());
            }
            if cp.seq == cur.seq && cp != cur {
                return Err("conflicting snapshot checkpoint at equal seq".into());
            }
            if cp.seq > cur.seq && cp.cum_fee < cur.cum_fee {
                return Err("corrupted snapshot checkpoint regresses cum_fee".into());
            }
        }

        // Verify RFC 8032 Ed25519 signatures for EVERY channel checkpoint in the snapshot.
        let pk = self.public();
        for cp in snap.checkpoints.values() {
            let msg = state_message(
                &cp.channel_pda,
                cp.seq,
                cp.cum_fee,
                &cp.mmr_root,
                &cp.receipt_leaf,
            );
            if !verify_state(&pk, &msg, &cp.user_sig) {
                return Err("snapshot checkpoint signature rejected under delegated pk_chan".into());
            }
        }

        // Commit all restored checkpoints and active_channel atomically.
        for (ch, cp) in &snap.checkpoints {
            if self.checkpoints.get(ch).is_none_or(|cur| cp.seq > cur.seq) {
                self.checkpoints.insert(*ch, *cp);
            }
        }
        if snap.active_channel.is_some() {
            self.active_channel = snap.active_channel;
        }

        self.revision = self.revision.max(snap.revision);
        if self.latch_anchor.is_none_or(|cur| cand_anchor.water_mark() >= cur.water_mark()) {
            self.latch_anchor = Some(cand_anchor);
        }
        self.awaiting_anchor_sync = false;
        Ok(snap)
    }

    pub fn vault_seal(&self, nonce: [u8; 12], aad: &[u8], plaintext: &[u8]) -> Option<Vec<u8>> {
        Some(seal(&**self.vault_key.as_ref()?, nonce, aad, plaintext))
    }

    pub fn vault_open(&self, aad: &[u8], blob: &[u8]) -> Option<Vec<u8>> {
        open(&**self.vault_key.as_ref()?, aad, blob)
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

/// Verify a `127`-byte `DRGCHN/STATE/v1` channel state voucher under strict RFC 8032 Ed25519
/// (`verify_strict` rejects small-order points and non-canonical scalars `S >= L`).
pub fn verify_state(pk: &[u8; 32], msg: &[u8], sig: &[u8; 64]) -> bool {
    ChannelVoucherPayload::decode(msg).is_some()
        && VerifyingKey::from_bytes(pk)
            .is_ok_and(|k| k.verify_strict(msg, &Signature::from_bytes(sig)).is_ok())
}
