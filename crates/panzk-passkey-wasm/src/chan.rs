//! Session keys derived from one WebAuthn `prf` output: a `DRGCHN01` channel-state signer, a
//! blinded conversation-prefix HMAC indexer, and an AES-256-GCM memory + session-snapshot vault,
//! all inside the module's linear memory.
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
//! * `DRGCHN/STATE/v1` states are signed byte-for-byte as `dreggference-program`,
//!   `dreggference-node`, and `keygate` (`TAG_SIGN_CHANNEL_STATE = 4`) expect:
//!   `15 B domain || channel (32) || seq (8 LE) || cum_fee (8 LE) || mmr_root (32) || receipt_leaf (32)`.

use aes_gcm::aead::{Aead, KeyInit, Payload};
use aes_gcm::{Aes256Gcm, Nonce};
use dsig_realcrypto::sha256::sha256;
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use panzk_passkey::Zeroizing;
pub use panzk_passkey::delegation::{
    ChannelVoucherPayload, DELEGATE_DOMAIN, STATE_DOMAIN, STATE_MESSAGE_LEN, delegation_challenge,
};

pub const VAULT_INFO: &[u8] = b"DRGCHN/VAULT/v1";
pub const WRAP_INFO: &[u8] = b"DRGCHN/CHANWRAP/v1";
pub const KV_INDEX_INFO: &[u8] = b"DRGCHN/KV-INDEX/v1";
pub const KV_PREFIX_DOMAIN: &[u8] = b"DRGCHN/KV-PREFIX/v1";

pub const SNAPSHOT_MAGIC: &[u8; 8] = b"DRGSNAP1";
pub const SNAPSHOT_VERSION: u8 = 1;
pub const SNAPSHOT_AAD_DOMAIN: &[u8] = b"DRGCHN/SNAPSHOT-AAD/v1";

pub const MAX_STEERING_COORDS: usize = 4096;
pub const MAX_STEERING_LABEL_BYTES: usize = 256;
pub const MAX_KV_INDEX_ENTRIES: usize = 256;
pub const MAX_SNAPSHOT_NOTE_BYTES: usize = 65_536;
pub const CHECKPOINT_ENCODED_LEN: usize = 32 + 8 + 8 + 32 + 32 + 64;
pub const KV_ENTRY_ENCODED_LEN: usize = 32 + 8 + 4 + 32;

const VAULT_BLOB_MIN: usize = 12 + 16;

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
    pub checkpoint: Option<ChannelCheckpoint>,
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
    pub fn encode(&self) -> Result<Vec<u8>, String> {
        if self.kv_entries.len() > MAX_KV_INDEX_ENTRIES {
            return Err(format!("kv_entries exceeds {MAX_KV_INDEX_ENTRIES}"));
        }
        if self.note.len() > MAX_SNAPSHOT_NOTE_BYTES {
            return Err(format!("snapshot note exceeds {MAX_SNAPSHOT_NOTE_BYTES} bytes"));
        }
        let mut out = Vec::with_capacity(256 + self.kv_entries.len() * KV_ENTRY_ENCODED_LEN + self.note.len());
        out.extend_from_slice(SNAPSHOT_MAGIC);
        out.push(SNAPSHOT_VERSION);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.revision.to_le_bytes());
        match &self.checkpoint {
            None => out.push(0),
            Some(cp) => {
                if cp.seq == 0 {
                    return Err("channel checkpoint seq must be >= 1".into());
                }
                out.push(1);
                out.extend_from_slice(&cp.encode());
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
        let checkpoint = match take_exact(&mut rest, 1, "has_checkpoint")?[0] {
            0 => None,
            1 => {
                let raw = take_exact(&mut rest, CHECKPOINT_ENCODED_LEN, "checkpoint")?;
                let cp = ChannelCheckpoint::decode(raw).ok_or("malformed checkpoint")?;
                if cp.seq == 0 {
                    return Err("snapshot checkpoint seq must be >= 1".into());
                }
                Some(cp)
            }
            tag => return Err(format!("non-canonical has_checkpoint tag {tag}")),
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
        Ok(Self { epoch, revision, checkpoint, steering, kv_entries, note })
    }
}

/// One open passkey-delegated session.
pub struct Session {
    pub epoch: u64,
    key: SigningKey,
    vault_key: Option<Zeroizing<[u8; 32]>>,
    kv_index_key: Option<Zeroizing<[u8; 32]>>,
    checkpoint: Option<ChannelCheckpoint>,
    revision: u64,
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
            checkpoint: None,
            revision: 0,
        }
    }

    pub fn public(&self) -> [u8; 32] {
        self.key.verifying_key().to_bytes()
    }

    pub fn challenge(&self) -> [u8; 32] {
        delegation_challenge(&self.public(), self.epoch)
    }

    pub fn checkpoint(&self) -> Option<&ChannelCheckpoint> {
        self.checkpoint.as_ref()
    }

    pub fn revision(&self) -> u64 {
        self.revision
    }

    /// Derive `vault_key`, `kv_index_key`, and `wrap_key` from the tap's `prf` output and wrap the
    /// channel key for later taps. Returns `nonce (12) || ciphertext (32) || tag (16)`.
    pub fn open(&mut self, prf: &[u8; 32], nonce: [u8; 12]) -> Vec<u8> {
        self.vault_key = Some(Zeroizing::new(hkdf32(b"", prf, VAULT_INFO)));
        self.kv_index_key = Some(Zeroizing::new(hkdf32(b"", prf, KV_INDEX_INFO)));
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

    /// Recover a session from a wrapped key. `pk_chan` and `epoch` are authenticated via AEAD AAD
    /// and checked against the unwrapped Ed25519 verifying key.
    pub fn restore(prf: &[u8; 32], epoch: u64, pk_chan: &[u8; 32], wrapped: &[u8]) -> Option<Self> {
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
            checkpoint: None,
            revision: 0,
        })
    }

    /// Stateless `DRGCHN/STATE/v1` signature (used for explicit test vectors and throughput loops).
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

    /// Monotonic checkpoint-tracked `DRGCHN/STATE/v1` signer: enforces `seq >= 1`, refuses sequence
    /// rollback (`seq <= prev.seq`) or fee regression (`cum_fee < prev.cum_fee`) on the active
    /// `channel_pda`, and updates `self.checkpoint`.
    pub fn sign_tracked_state(
        &mut self,
        channel: &[u8; 32],
        seq: u64,
        cum_fee: u64,
        mmr_root: &[u8; 32],
        receipt_leaf: &[u8; 32],
    ) -> Result<([u8; STATE_MESSAGE_LEN], [u8; 64]), String> {
        if seq == 0 {
            return Err("DRGCHN01 state seq must be >= 1".into());
        }
        if let Some(prev) = &self.checkpoint
            && prev.channel_pda == *channel
        {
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
        let (msg, sig) = self.sign_state(channel, seq, cum_fee, mmr_root, receipt_leaf);
        self.checkpoint = Some(ChannelCheckpoint {
            channel_pda: *channel,
            seq,
            cum_fee,
            mmr_root: *mmr_root,
            receipt_leaf: *receipt_leaf,
            user_sig: sig,
        });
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

    /// Seal a structured versioned [`SessionSnapshot`] (`DRGSNAP1`) carrying the current monotonic
    /// `DRGCHN01` checkpoint, private residual-steering vector, and blinded KV prefix index.
    pub fn snapshot_seal(
        &mut self,
        nonce: [u8; 12],
        steering: Option<SteeringVector>,
        kv_entries: Vec<KvPrefixEntry>,
        note: String,
    ) -> Result<Vec<u8>, String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore first".to_string())?;
        let next_rev = self.revision.checked_add(1).ok_or("snapshot revision overflow")?;
        let snap = SessionSnapshot {
            epoch: self.epoch,
            revision: next_rev,
            checkpoint: self.checkpoint,
            steering,
            kv_entries,
            note,
        };
        let encoded = Zeroizing::new(snap.encode()?);
        let aad = self.snapshot_aad();
        let blob = seal(&**vk, nonce, &aad, &encoded);
        self.revision = next_rev;
        Ok(blob)
    }

    /// Decrypt, authenticate, and validate a [`SessionSnapshot`] (`DRGSNAP1`), verifying any
    /// embedded `DRGCHN01` signature under `self.public()` and restoring monotonic checkpoint state.
    pub fn snapshot_open(&mut self, blob: &[u8]) -> Result<SessionSnapshot, String> {
        let vk = self
            .vault_key
            .as_ref()
            .ok_or_else(|| "vault is locked: call session_open or session_restore first".to_string())?;
        let aad = self.snapshot_aad();
        let pt = Zeroizing::new(
            open(&**vk, &aad, blob).ok_or_else(|| "snapshot ciphertext did not authenticate".to_string())?,
        );
        let snap = SessionSnapshot::decode(&pt)?;
        if snap.epoch != self.epoch {
            return Err("snapshot epoch does not match open session".into());
        }
        if let Some(cp) = &snap.checkpoint {
            let msg = state_message(&cp.channel_pda, cp.seq, cp.cum_fee, &cp.mmr_root, &cp.receipt_leaf);
            if !verify_state(&self.public(), &msg, &cp.user_sig) {
                return Err("snapshot checkpoint signature rejected under delegated pk_chan".into());
            }
            let should_install = match &self.checkpoint {
                None => true,
                Some(cur) if cur.channel_pda != cp.channel_pda => true,
                Some(cur) => {
                    if cp.seq < cur.seq {
                        return Err("stale snapshot checkpoint seq below active session".into());
                    }
                    if cp.seq == cur.seq && cp != cur {
                        return Err("conflicting snapshot checkpoint at equal seq".into());
                    }
                    if cp.seq > cur.seq && cp.cum_fee < cur.cum_fee {
                        return Err("corrupted snapshot checkpoint regresses cum_fee".into());
                    }
                    cp.seq > cur.seq
                }
            };
            if should_install {
                self.checkpoint = Some(*cp);
            }
        }
        self.revision = self.revision.max(snap.revision);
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
