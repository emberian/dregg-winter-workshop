//! Bushel discovery drop: private-note and `CoReceipt` discovery with no tag a directory can read.
//!
//! Systems that let a recipient find its private notes by querying a deterministic per-note tag
//! (a hash the sender and recipient both derive) show every full node which tags each client asks
//! for, and with it who talks to whom and when. Trial-decrypting every log instead does not scale
//! to phones. This module replaces both with a bucketed dead drop read by PIR:
//!
//! * A sender and recipient share a 32-byte channel secret (established once, e.g. by the hybrid
//!   `ML-KEM-768 + Decaf448` encapsulation `dregg-onion` already uses). [`BushelDiscoveryDrop`]
//!   derives from it, per epoch, a pseudorandom bucket index and per-row AEAD keys.
//! * The sender deposits a fixed-size [`DISCOVERY_ROW_BYTES`] row — a [`DiscoveryNote`] naming a
//!   `CoReceipt` digest or a salted-leaf delta `(cell_idx, salted_leaf_digest)`, sealed under
//!   `ChaCha20-Poly1305` with the epoch and bucket bound as AAD — into that bucket of the
//!   directory's open epoch ([`DeadDropPirDirectory::deposit`]). Every row has the same length and
//!   looks uniformly random to the directory.
//! * At rollover the directory freezes each bucket into one board slot ([`FrozenEpochBoard`]), rows
//!   sorted so replicas that received the same deposits in any order hold byte-identical boards.
//! * The recipient fetches its whole bucket with two-server DPF PIR ([`discovery_pir_bodies`]): each
//!   directory replica receives one DPF key share, computationally independent of the bucket
//!   index, and answers by scanning every bucket. It then trial-decrypts only that bucket's
//!   `rows_per_bucket` rows ([`BushelDiscoveryDrop::open_bucket`]).
//!
//! The bucket index rotates every epoch, so even a recipient's own deposits across epochs are
//! unlinkable at the directory. Senders reach the directory anonymously (deposits ride
//! `dregg-onion`), so the directory learns only how many rows landed in each bucket, never who
//! deposited them or which bucket any recipient read.
//!
//! ## First contact
//! A channel secret needs one hybrid `ML-KEM-768 + Decaf448` encapsulation to reach the recipient,
//! and its `1,144 B` capsule does not fit a [`DISCOVERY_ROW_BYTES`] row. A second directory with
//! [`HANDSHAKE_ROW_BYTES`] rows carries it: [`seal_first_contact`] encapsulates to the recipient's
//! published static key, seals a [`FirstContactOffer`] under the encapsulated key and names the
//! bucket [`handshake_bucket`] derives from the hash of that key and the epoch. The recipient
//! fetches that bucket with the same two-server DPF PIR and opens it with
//! [`open_first_contacts`]; both sides then hold the channel secret of a [`BushelDiscoveryDrop`].
//! The bucket of a recipient is public, so the directory learns how many first contacts each
//! bucket received (every recipient hashing to it is a candidate) and nothing about who read it.

use std::collections::BTreeMap;
use std::sync::Arc;

use chacha20poly1305::aead::{AeadInPlace, KeyInit};
use chacha20poly1305::{ChaCha20Poly1305, Nonce, Tag};

use aes::cipher::zeroize::Zeroize;
use dregg_id::decaf448::DECAF448_LEN;
use dregg_id::mlkem768::CT_BYTES as MLKEM_CT_LEN;
use dregg_onion::hornet::{
    decapsulate_worker_session_key, encapsulate_worker_session_key, WorkerKeypair, WorkerPublicKey,
    WorkerSessionCapsule,
};

use super::{
    content_address, dpf_gen, Board, DeadDropError, FrozenEpochBoard, SLOT_HEADER,
};
use dragons_breath_core::field::Xof;

/// Fixed size of one deposited row: `salt[16] || ciphertext[224] || tag[16]`.
pub const DISCOVERY_ROW_BYTES: usize = 256;
const ROW_SALT: usize = 16;
const ROW_TAG: usize = 16;
/// Sealed plaintext bytes per row.
pub const DISCOVERY_ROW_PLAIN: usize = DISCOVERY_ROW_BYTES - ROW_SALT - ROW_TAG;
/// Bytes of a 50-byte `TurboSHAKE256` digest (`Digest50`).
pub const DIGEST50: usize = 50;
const NOTE_FIXED: usize = 1 + 1 + 8 + DIGEST50 + 1;
/// Largest opaque body a [`DiscoveryNote`] can carry.
pub const DISCOVERY_NOTE_BODY_MAX: usize = DISCOVERY_ROW_PLAIN - NOTE_FIXED;

const KIND_CO_RECEIPT: u8 = 1;
const KIND_SALTED_LEAF: u8 = 2;
const FLAG_MORTAL: u8 = 1;

/// What a sender tells a recipient through the drop. The full `CoReceipt` (with its proofs) is far
/// larger than a row; the note carries what the recipient needs to recognise and fetch or fill it.
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum DiscoveryNote {
    /// A half-turn `CoReceipt` addressed to the recipient: its canonical 50-byte digest, its mortal
    /// expiry era if any, and an opaque body (e.g. where to fetch the receipt, or a fill hint).
    CoReceipt {
        digest: [u8; DIGEST50],
        expiry_era: Option<u64>,
        body: Vec<u8>,
    },
    /// A shared-object cell the recipient now holds: `(cell_idx, salted_leaf_digest)` plus an opaque
    /// body (typically the leaf's value and salt, so the recipient can open and spend it).
    SaltedLeafDelta {
        index: u64,
        new_leaf: [u8; DIGEST50],
        body: Vec<u8>,
    },
}

impl DiscoveryNote {
    fn encode(&self) -> Result<[u8; DISCOVERY_ROW_PLAIN], DeadDropError> {
        let (kind, flags, word, digest, body) = match self {
            DiscoveryNote::CoReceipt { digest, expiry_era, body } => (
                KIND_CO_RECEIPT,
                if expiry_era.is_some() { FLAG_MORTAL } else { 0 },
                expiry_era.unwrap_or(0),
                digest,
                body,
            ),
            DiscoveryNote::SaltedLeafDelta { index, new_leaf, body } => {
                (KIND_SALTED_LEAF, 0, *index, new_leaf, body)
            }
        };
        if body.len() > DISCOVERY_NOTE_BODY_MAX {
            return Err(DeadDropError::PayloadTooLarge { have: body.len(), max: DISCOVERY_NOTE_BODY_MAX });
        }
        let mut out = [0u8; DISCOVERY_ROW_PLAIN];
        out[0] = kind;
        out[1] = flags;
        out[2..10].copy_from_slice(&word.to_le_bytes());
        out[10..10 + DIGEST50].copy_from_slice(digest);
        out[10 + DIGEST50] = body.len() as u8;
        out[NOTE_FIXED..NOTE_FIXED + body.len()].copy_from_slice(body);
        Ok(out)
    }

    fn decode(b: &[u8; DISCOVERY_ROW_PLAIN]) -> Option<Self> {
        let word = u64::from_le_bytes(b[2..10].try_into().ok()?);
        let digest: [u8; DIGEST50] = b[10..10 + DIGEST50].try_into().ok()?;
        let len = usize::from(b[10 + DIGEST50]);
        if len > DISCOVERY_NOTE_BODY_MAX || b[NOTE_FIXED + len..].iter().any(|&x| x != 0) {
            return None;
        }
        let body = b[NOTE_FIXED..NOTE_FIXED + len].to_vec();
        match (b[0], b[1]) {
            (KIND_CO_RECEIPT, 0) => Some(Self::CoReceipt { digest, expiry_era: None, body }),
            (KIND_CO_RECEIPT, FLAG_MORTAL) => {
                Some(Self::CoReceipt { digest, expiry_era: Some(word), body })
            }
            (KIND_SALTED_LEAF, 0) => Some(Self::SaltedLeafDelta { index: word, new_leaf: digest, body }),
            _ => None,
        }
    }
}

/// One direction of a sender -> recipient discovery channel.
pub struct BushelDiscoveryDrop {
    key: [u8; 32],
}

impl BushelDiscoveryDrop {
    /// Derive the channel named `label` (e.g. `b"maker->taker"`) from a 32-byte shared secret.
    pub fn new(shared_secret: &[u8; 32], label: &[u8]) -> Self {
        let mut h = blake3::Hasher::new_keyed(shared_secret);
        h.update(b"DRAGONSBREATH/DISCOVERY/CHANNEL/v1");
        h.update(&(label.len() as u64).to_le_bytes());
        h.update(label);
        Self { key: *h.finalize().as_bytes() }
    }

    /// This channel's bucket in `epoch` of a directory with `n_buckets` buckets.
    pub fn bucket(&self, epoch: u64, n_buckets: usize) -> u32 {
        let mut h = blake3::Hasher::new_keyed(&self.key);
        h.update(b"DRAGONSBREATH/DISCOVERY/BUCKET/v1");
        h.update(&epoch.to_le_bytes());
        let mut w = [0u8; 16];
        h.finalize_xof().fill(&mut w);
        (u128::from_le_bytes(w) % n_buckets.max(1) as u128) as u32
    }

    fn row_cipher(&self, epoch: u64, bucket: u32, salt: &[u8]) -> ChaCha20Poly1305 {
        let mut h = blake3::Hasher::new_keyed(&self.key);
        h.update(b"DRAGONSBREATH/DISCOVERY/ROW_KEY/v1");
        h.update(&epoch.to_le_bytes());
        h.update(&bucket.to_le_bytes());
        h.update(salt);
        ChaCha20Poly1305::new(h.finalize().as_bytes().into())
    }

    fn aad(epoch: u64, bucket: u32) -> [u8; 12] {
        let mut a = [0u8; 12];
        a[..8].copy_from_slice(&epoch.to_le_bytes());
        a[8..].copy_from_slice(&bucket.to_le_bytes());
        a
    }

    /// Seal `note` for `epoch`: returns the bucket to deposit into and the fixed-size row.
    pub fn seal_row(
        &self,
        epoch: u64,
        n_buckets: usize,
        note: &DiscoveryNote,
        rng: &mut Xof,
    ) -> Result<(u32, [u8; DISCOVERY_ROW_BYTES]), DeadDropError> {
        let bucket = self.bucket(epoch, n_buckets);
        let mut row = [0u8; DISCOVERY_ROW_BYTES];
        rng.bytes(&mut row[..ROW_SALT]);
        let mut plain = note.encode()?;
        let tag = self
            .row_cipher(epoch, bucket, &row[..ROW_SALT])
            .encrypt_in_place_detached(Nonce::from_slice(&[0u8; 12]), &Self::aad(epoch, bucket), &mut plain)
            .map_err(|_| DeadDropError::BadParams("row seal failed"))?;
        row[ROW_SALT..ROW_SALT + DISCOVERY_ROW_PLAIN].copy_from_slice(&plain);
        row[ROW_SALT + DISCOVERY_ROW_PLAIN..].copy_from_slice(tag.as_slice());
        Ok((bucket, row))
    }

    /// Trial-decrypt the rows of `bucket` (concatenated [`DISCOVERY_ROW_BYTES`] rows); rows sealed
    /// for other channels, filler, or anything tampered with are skipped.
    pub fn open_bucket(&self, epoch: u64, bucket: u32, rows: &[u8]) -> Vec<DiscoveryNote> {
        let aad = Self::aad(epoch, bucket);
        rows.chunks_exact(DISCOVERY_ROW_BYTES)
            .filter_map(|row| {
                let mut plain: [u8; DISCOVERY_ROW_PLAIN] =
                    row[ROW_SALT..ROW_SALT + DISCOVERY_ROW_PLAIN].try_into().ok()?;
                self.row_cipher(epoch, bucket, &row[..ROW_SALT])
                    .decrypt_in_place_detached(
                        Nonce::from_slice(&[0u8; 12]),
                        &aad,
                        &mut plain,
                        Tag::from_slice(&row[ROW_SALT + DISCOVERY_ROW_PLAIN..]),
                    )
                    .ok()?;
                DiscoveryNote::decode(&plain)
            })
            .collect()
    }
}

/// The open epoch of a discovery directory: `n_buckets` buckets of `rows_per_bucket` rows of
/// `row_bytes` bytes each ([`DISCOVERY_ROW_BYTES`] for notes, [`HANDSHAKE_ROW_BYTES`] for first
/// contacts).
#[derive(Clone, Debug)]
pub struct DeadDropPirDirectory {
    epoch: u64,
    n_buckets: usize,
    rows_per_bucket: usize,
    row_bytes: usize,
    buckets: Vec<Vec<Vec<u8>>>,
}

impl DeadDropPirDirectory {
    /// A directory of [`DISCOVERY_ROW_BYTES`] note rows.
    pub fn new(epoch: u64, n_buckets: usize, rows_per_bucket: usize) -> Result<Self, DeadDropError> {
        Self::with_row_bytes(epoch, n_buckets, rows_per_bucket, DISCOVERY_ROW_BYTES)
    }

    /// A directory whose rows are `row_bytes` bytes each.
    pub fn with_row_bytes(
        epoch: u64,
        n_buckets: usize,
        rows_per_bucket: usize,
        row_bytes: usize,
    ) -> Result<Self, DeadDropError> {
        if n_buckets == 0 || n_buckets > u32::MAX as usize || rows_per_bucket == 0 || row_bytes == 0 {
            return Err(DeadDropError::BadParams("discovery directory needs buckets and rows"));
        }
        Ok(Self { epoch, n_buckets, rows_per_bucket, row_bytes, buckets: vec![Vec::new(); n_buckets] })
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn n_buckets(&self) -> usize {
        self.n_buckets
    }

    pub fn rows_per_bucket(&self) -> usize {
        self.rows_per_bucket
    }

    pub fn row_bytes(&self) -> usize {
        self.row_bytes
    }

    /// Board slot size of one frozen bucket.
    pub fn slot_bytes(&self) -> usize {
        SLOT_HEADER + self.rows_per_bucket * self.row_bytes
    }

    /// Rows deposited so far in each bucket (what the directory itself can see).
    pub fn fill(&self) -> Vec<usize> {
        self.buckets.iter().map(Vec::len).collect()
    }

    /// Deposit one sealed row into `bucket`. A full bucket refuses further rows this epoch.
    pub fn deposit(&mut self, bucket: u32, row: &[u8]) -> Result<(), DeadDropError> {
        if row.len() != self.row_bytes {
            return Err(DeadDropError::QueryLength { have: row.len(), want: self.row_bytes });
        }
        let n_buckets = self.n_buckets;
        let b = self
            .buckets
            .get_mut(bucket as usize)
            .ok_or(DeadDropError::IndexOutOfRange { index: bucket as usize, n_slots: n_buckets })?;
        if b.len() == self.rows_per_bucket {
            return Err(DeadDropError::BoardFull);
        }
        b.push(row.to_vec());
        Ok(())
    }

    /// Freeze into a PIR board: slot `b` holds bucket `b`'s rows, sorted and zero-filled to
    /// `rows_per_bucket`, so equal deposit multisets give byte-identical boards on every replica.
    pub fn freeze(self) -> Result<FrozenEpochBoard, DeadDropError> {
        let mut board = Board::new(self.epoch, self.n_buckets, self.slot_bytes())?;
        let mut slot = vec![0u8; self.rows_per_bucket * self.row_bytes];
        for mut rows in self.buckets {
            rows.sort_unstable();
            slot.fill(0);
            for (dst, row) in slot.chunks_exact_mut(self.row_bytes).zip(&rows) {
                dst.copy_from_slice(row);
            }
            board.post(&slot)?;
        }
        Ok(FrozenEpochBoard::freeze(board))
    }
}

/// Open discovery epoch plus retained frozen epochs, mirroring [`super::EpochBoardManager`].
pub struct DiscoveryDirectoryManager {
    active: DeadDropPirDirectory,
    frozen: BTreeMap<u64, Arc<FrozenEpochBoard>>,
    max_retained: usize,
}

impl DiscoveryDirectoryManager {
    pub fn new(initial: DeadDropPirDirectory, max_retained: usize) -> Self {
        Self { active: initial, frozen: BTreeMap::new(), max_retained: max_retained.max(1) }
    }

    pub fn active(&self) -> &DeadDropPirDirectory {
        &self.active
    }

    /// Deposit into the open epoch; returns that epoch.
    pub fn deposit(&mut self, bucket: u32, row: &[u8]) -> Result<u64, DeadDropError> {
        self.active.deposit(bucket, row)?;
        Ok(self.active.epoch())
    }

    /// Freeze the open epoch for PIR and open the next one.
    pub fn rollover(&mut self) -> Result<Arc<FrozenEpochBoard>, DeadDropError> {
        let next_epoch =
            self.active.epoch().checked_add(1).ok_or(DeadDropError::BadParams("epoch overflow"))?;
        let next = DeadDropPirDirectory::with_row_bytes(
            next_epoch,
            self.active.n_buckets,
            self.active.rows_per_bucket,
            self.active.row_bytes,
        )?;
        let prev = std::mem::replace(&mut self.active, next);
        let epoch = prev.epoch();
        let frozen = Arc::new(prev.freeze()?);
        self.frozen.insert(epoch, frozen.clone());
        while self.frozen.len() > self.max_retained {
            if let Some(&oldest) = self.frozen.keys().next() {
                self.frozen.remove(&oldest);
            }
        }
        Ok(frozen)
    }

    pub fn frozen_epoch(&self, epoch: u64) -> Option<Arc<FrozenEpochBoard>> {
        self.frozen.get(&epoch).cloned()
    }
}

/// The two DPF PIR request bodies (`epoch_le8 || DpfKey`) for fetching `bucket`; body `i` goes to
/// directory replica `i`. Each body alone is independent of `bucket`.
pub fn discovery_pir_bodies(
    epoch: u64,
    n_buckets: usize,
    bucket: u32,
    rng: &mut Xof,
) -> Result<[Vec<u8>; 2], DeadDropError> {
    let [k0, k1] = dpf_gen(n_buckets, bucket as usize, rng)?;
    let body = |k: &super::DpfKey| {
        let mut b = Vec::with_capacity(8 + k.wire_bytes());
        b.extend_from_slice(&epoch.to_le_bytes());
        b.extend_from_slice(&k.to_bytes());
        b
    };
    Ok([body(&k0), body(&k1)])
}

/// Check a retrieved bucket slot of note rows (the XOR of both replicas' answers) and return its
/// rows.
pub fn bucket_rows(epoch: u64, rows_per_bucket: usize, raw: &[u8]) -> Result<Vec<u8>, DeadDropError> {
    bucket_rows_of(epoch, rows_per_bucket, DISCOVERY_ROW_BYTES, raw)
}

/// [`bucket_rows`] for a directory whose rows are `row_bytes` bytes each.
pub fn bucket_rows_of(
    epoch: u64,
    rows_per_bucket: usize,
    row_bytes: usize,
    raw: &[u8],
) -> Result<Vec<u8>, DeadDropError> {
    let want = rows_per_bucket.checked_mul(row_bytes).ok_or(DeadDropError::Integrity)?;
    if raw.len() < SLOT_HEADER + want {
        return Err(DeadDropError::Integrity);
    }
    let len = u32::from_le_bytes(raw[32..36].try_into().map_err(|_| DeadDropError::Integrity)?) as usize;
    let rows = &raw[SLOT_HEADER..SLOT_HEADER + want];
    if len != want || content_address(epoch, rows) != raw[..32] {
        return Err(DeadDropError::Integrity);
    }
    Ok(rows.to_vec())
}

// ---------------------------------------------------------------------------------------------
// First contact: the capsule that starts a channel between parties who have never met
// ---------------------------------------------------------------------------------------------

/// Fixed size of one first-contact row:
/// `mlkem_ct[1088] || ephem_dh[56] || ciphertext[120] || tag[16]`.
pub const HANDSHAKE_ROW_BYTES: usize = 1280;
const HANDSHAKE_CAPSULE: usize = MLKEM_CT_LEN + DECAF448_LEN;
/// Sealed plaintext bytes per first-contact row.
pub const HANDSHAKE_ROW_PLAIN: usize = HANDSHAKE_ROW_BYTES - HANDSHAKE_CAPSULE - ROW_TAG;
/// Largest opaque body a [`FirstContactOffer`] can carry.
pub const HANDSHAKE_OFFER_BODY_MAX: usize = HANDSHAKE_ROW_PLAIN - NOTE_FIXED;
const _: () = assert!(HANDSHAKE_CAPSULE == 1144 && HANDSHAKE_ROW_PLAIN == 120);

/// Domain of the hybrid encapsulation of a first contact, so its key is never the key of an
/// onion worker session to the same public key.
const HANDSHAKE_KEM_DOMAIN: u32 = 0x4853_4B31;
const OFFER_VERSION: u8 = 1;

/// What a stranger offers a recipient it has never met: the digest of a `CoReceipt` it wants
/// filled, the offer's mortal expiry era if any, and an opaque body (a fetch hint, or the hash of
/// the sender's own contact key).
#[derive(Clone, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub struct FirstContactOffer {
    pub co_receipt: [u8; DIGEST50],
    pub expiry_era: Option<u64>,
    pub body: Vec<u8>,
}

impl FirstContactOffer {
    fn encode(&self) -> Result<[u8; HANDSHAKE_ROW_PLAIN], DeadDropError> {
        if self.body.len() > HANDSHAKE_OFFER_BODY_MAX {
            return Err(DeadDropError::PayloadTooLarge { have: self.body.len(), max: HANDSHAKE_OFFER_BODY_MAX });
        }
        let mut out = [0u8; HANDSHAKE_ROW_PLAIN];
        out[0] = OFFER_VERSION;
        out[1] = if self.expiry_era.is_some() { FLAG_MORTAL } else { 0 };
        out[2..10].copy_from_slice(&self.expiry_era.unwrap_or(0).to_le_bytes());
        out[10..10 + DIGEST50].copy_from_slice(&self.co_receipt);
        out[10 + DIGEST50] = self.body.len() as u8;
        out[NOTE_FIXED..NOTE_FIXED + self.body.len()].copy_from_slice(&self.body);
        Ok(out)
    }

    fn decode(b: &[u8; HANDSHAKE_ROW_PLAIN]) -> Option<Self> {
        let word = u64::from_le_bytes(b[2..10].try_into().ok()?);
        let co_receipt: [u8; DIGEST50] = b[10..10 + DIGEST50].try_into().ok()?;
        let len = usize::from(b[10 + DIGEST50]);
        if len > HANDSHAKE_OFFER_BODY_MAX || b[NOTE_FIXED + len..].iter().any(|&x| x != 0) {
            return None;
        }
        let expiry_era = match (b[0], b[1]) {
            (OFFER_VERSION, 0) if word == 0 => None,
            (OFFER_VERSION, FLAG_MORTAL) => Some(word),
            _ => return None,
        };
        Some(Self { co_receipt, expiry_era, body: b[NOTE_FIXED..NOTE_FIXED + len].to_vec() })
    }
}

/// A first contact as its recipient opens it: the offer, and the 32-byte secret both sides now
/// share. `BushelDiscoveryDrop::new(&channel_secret, label)` gives each direction of the channel.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct OpenedFirstContact {
    pub offer: FirstContactOffer,
    pub channel_secret: [u8; 32],
}

/// The hash a recipient's first-contact bucket is derived from: both halves of its published
/// static hybrid key.
pub fn recipient_pk_hash(recipient: &WorkerPublicKey) -> [u8; 32] {
    let mut h = blake3::Hasher::new();
    h.update(b"DRAGONSBREATH/HANDSHAKE/RECIPIENT/v1");
    h.update(&recipient.mlkem768_ek);
    h.update(&recipient.decaf448_pk.compress().0);
    *h.finalize().as_bytes()
}

/// The first-contact bucket of the recipient with key hash `pk_hash` in `epoch` of a directory
/// with `n_buckets` buckets. Anyone who knows the recipient's key can compute it.
pub fn handshake_bucket(pk_hash: &[u8; 32], epoch: u64, n_buckets: usize) -> u32 {
    let mut h = blake3::Hasher::new();
    h.update(b"DRAGONSBREATH/HANDSHAKE/BUCKET/v1");
    h.update(pk_hash);
    h.update(&epoch.to_le_bytes());
    let mut w = [0u8; 16];
    h.finalize_xof().fill(&mut w);
    (u128::from_le_bytes(w) % n_buckets.max(1) as u128) as u32
}

fn handshake_aad(pk_hash: &[u8; 32], epoch: u64, bucket: u32) -> [u8; 44] {
    let mut a = [0u8; 44];
    a[..32].copy_from_slice(pk_hash);
    a[32..40].copy_from_slice(&epoch.to_le_bytes());
    a[40..].copy_from_slice(&bucket.to_le_bytes());
    a
}

/// The row cipher and the channel secret of one encapsulation. The encapsulated key is fresh per
/// row, so the row cipher is used once.
fn handshake_keys(session_key: &[u8; 32], epoch: u64, bucket: u32) -> (ChaCha20Poly1305, [u8; 32]) {
    let derive = |label: &[u8]| {
        let mut h = blake3::Hasher::new_keyed(session_key);
        h.update(label);
        h.update(&epoch.to_le_bytes());
        h.update(&bucket.to_le_bytes());
        *h.finalize().as_bytes()
    };
    let mut row_key = derive(b"DRAGONSBREATH/HANDSHAKE/ROW_KEY/v1");
    let cipher = ChaCha20Poly1305::new((&row_key).into());
    row_key.zeroize();
    (cipher, derive(b"DRAGONSBREATH/HANDSHAKE/CHANNEL_SECRET/v1"))
}

/// Seal `offer` to a recipient known only by its published static hybrid key: returns the bucket
/// to deposit into, the fixed-size row and the channel secret the recipient will derive on
/// opening it. Every replica must receive the same row.
pub fn seal_first_contact(
    recipient: &WorkerPublicKey,
    epoch: u64,
    n_buckets: usize,
    offer: &FirstContactOffer,
) -> Result<(u32, [u8; HANDSHAKE_ROW_BYTES], [u8; 32]), DeadDropError> {
    let mut plain = offer.encode()?;
    let pk_hash = recipient_pk_hash(recipient);
    let bucket = handshake_bucket(&pk_hash, epoch, n_buckets);
    let (capsule, mut session_key) = encapsulate_worker_session_key(recipient, HANDSHAKE_KEM_DOMAIN)
        .map_err(|_| DeadDropError::BadParams("first-contact encapsulation failed"))?;
    let (cipher, channel_secret) = handshake_keys(&session_key, epoch, bucket);
    session_key.zeroize();
    let tag = cipher
        .encrypt_in_place_detached(Nonce::from_slice(&[0u8; 12]), &handshake_aad(&pk_hash, epoch, bucket), &mut plain)
        .map_err(|_| DeadDropError::BadParams("first-contact seal failed"))?;
    let mut row = [0u8; HANDSHAKE_ROW_BYTES];
    row[..MLKEM_CT_LEN].copy_from_slice(&capsule.mlkem_ct);
    row[MLKEM_CT_LEN..HANDSHAKE_CAPSULE].copy_from_slice(&capsule.ephem_dh);
    row[HANDSHAKE_CAPSULE..HANDSHAKE_CAPSULE + HANDSHAKE_ROW_PLAIN].copy_from_slice(&plain);
    row[HANDSHAKE_CAPSULE + HANDSHAKE_ROW_PLAIN..].copy_from_slice(tag.as_slice());
    Ok((bucket, row, channel_secret))
}

/// Open the first contacts addressed to `recipient` among the rows of its bucket (concatenated
/// [`HANDSHAKE_ROW_BYTES`] rows). Rows for other recipients of the bucket, filler and anything
/// tampered with are skipped: decapsulating them gives a key their tag does not verify under.
pub fn open_first_contacts(
    recipient: &WorkerKeypair,
    epoch: u64,
    n_buckets: usize,
    rows: &[u8],
) -> Vec<OpenedFirstContact> {
    let pk_hash = recipient_pk_hash(&recipient.public);
    let bucket = handshake_bucket(&pk_hash, epoch, n_buckets);
    let aad = handshake_aad(&pk_hash, epoch, bucket);
    rows.chunks_exact(HANDSHAKE_ROW_BYTES)
        .filter(|row| row.iter().any(|&b| b != 0))
        .filter_map(|row| {
            let capsule = WorkerSessionCapsule {
                mlkem_ct: row[..MLKEM_CT_LEN].try_into().ok()?,
                ephem_dh: row[MLKEM_CT_LEN..HANDSHAKE_CAPSULE].try_into().ok()?,
            };
            let mut session_key =
                decapsulate_worker_session_key(recipient, &capsule, HANDSHAKE_KEM_DOMAIN).ok()?;
            let (cipher, channel_secret) = handshake_keys(&session_key, epoch, bucket);
            session_key.zeroize();
            let mut plain: [u8; HANDSHAKE_ROW_PLAIN] =
                row[HANDSHAKE_CAPSULE..HANDSHAKE_CAPSULE + HANDSHAKE_ROW_PLAIN].try_into().ok()?;
            cipher
                .decrypt_in_place_detached(
                    Nonce::from_slice(&[0u8; 12]),
                    &aad,
                    &mut plain,
                    Tag::from_slice(&row[HANDSHAKE_CAPSULE + HANDSHAKE_ROW_PLAIN..]),
                )
                .ok()?;
            let offer = FirstContactOffer::decode(&plain)?;
            Some(OpenedFirstContact { offer, channel_secret })
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dead_drop::{dpf_answer, dpf_eval_all, os_rng, xor_reconstruct, DpfKey};

    fn note(i: u8) -> DiscoveryNote {
        DiscoveryNote::SaltedLeafDelta { index: 1000 + u64::from(i), new_leaf: [i; DIGEST50], body: vec![i; 40] }
    }

    #[test]
    fn notes_round_trip_and_foreign_rows_are_skipped() {
        let mut rng = os_rng();
        let ch = BushelDiscoveryDrop::new(&[7u8; 32], b"maker->taker");
        let other = BushelDiscoveryDrop::new(&[7u8; 32], b"taker->maker");
        let n = 64;
        let cr = DiscoveryNote::CoReceipt { digest: [9; DIGEST50], expiry_era: Some(77), body: b"fetch-here".to_vec() };
        let (b1, r1) = ch.seal_row(3, n, &cr, &mut rng).unwrap();
        let (b2, r2) = ch.seal_row(3, n, &note(5), &mut rng).unwrap();
        assert_eq!(b1, b2);
        let (_, foreign) = other.seal_row(3, n, &note(6), &mut rng).unwrap();
        let mut rows = [r1, foreign, r2].concat();
        rows.extend_from_slice(&[0u8; DISCOVERY_ROW_BYTES]);
        assert_eq!(ch.open_bucket(3, b1, &rows), vec![cr.clone(), note(5)]);
        // Wrong epoch or bucket binds nothing.
        assert!(ch.open_bucket(4, b1, &rows).is_empty());
        assert!(ch.open_bucket(3, b1 ^ 1, &rows).is_empty());
        let too_big = DiscoveryNote::CoReceipt { digest: [0; DIGEST50], expiry_era: None, body: vec![0; DISCOVERY_NOTE_BODY_MAX + 1] };
        assert!(ch.seal_row(3, n, &too_big, &mut rng).is_err());
    }

    #[test]
    fn replicas_freeze_identically_and_pir_returns_the_bucket() {
        let mut rng = os_rng();
        let ch = BushelDiscoveryDrop::new(&[1u8; 32], b"c");
        let (n, rows) = (32usize, 4usize);
        let sealed: Vec<(u32, [u8; DISCOVERY_ROW_BYTES])> =
            (0..3).map(|i| ch.seal_row(9, n, &note(i), &mut rng).unwrap()).collect();
        let mut d0 = DeadDropPirDirectory::new(9, n, rows).unwrap();
        let mut d1 = DeadDropPirDirectory::new(9, n, rows).unwrap();
        for (b, r) in &sealed {
            d0.deposit(*b, r).unwrap();
        }
        for (b, r) in sealed.iter().rev() {
            d1.deposit(*b, r).unwrap();
        }
        let bucket = sealed[0].0;
        d0.deposit(bucket, &[0xEE; DISCOVERY_ROW_BYTES]).unwrap();
        d1.deposit(bucket, &[0xEE; DISCOVERY_ROW_BYTES]).unwrap();
        assert_eq!(d0.deposit(bucket, &[0xEF; DISCOVERY_ROW_BYTES]), Err(DeadDropError::BoardFull));
        let (f0, f1) = (d0.freeze().unwrap(), d1.freeze().unwrap());
        assert_eq!(f0.digest(), f1.digest());

        let [q0, q1] = discovery_pir_bodies(9, n, bucket, &mut rng).unwrap();
        let a0 = dpf_answer(f0.board(), &DpfKey::from_bytes(&q0[8..]).unwrap()).unwrap();
        let a1 = dpf_answer(f1.board(), &DpfKey::from_bytes(&q1[8..]).unwrap()).unwrap();
        let got = bucket_rows(9, rows, &xor_reconstruct(&a0, &a1)).unwrap();
        let mut want: Vec<DiscoveryNote> = (0..3).map(note).collect();
        let mut opened = ch.open_bucket(9, bucket, &got);
        want.sort();
        opened.sort();
        assert_eq!(opened, want);
    }

    /// Two strangers: the sender knows only the recipient's published key. The recipient fetches
    /// its first-contact bucket by PIR, opens exactly the offers sealed to it, and both ends then
    /// run an ordinary note channel on the secret the capsule carried.
    #[test]
    fn first_contact_capsule_bootstraps_a_note_channel_through_a_pir_bucket() {
        use dregg_onion::hornet::generate_worker_keypair;
        let mut rng = os_rng();
        let (epoch, n, rows) = (12u64, 16usize, 4usize);
        let (bob, carol) = (generate_worker_keypair(), generate_worker_keypair());
        let offer = FirstContactOffer {
            co_receipt: [0x6B; DIGEST50],
            expiry_era: Some(640),
            body: b"fill me".to_vec(),
        };
        let (bucket, row, alice_secret) = seal_first_contact(&bob.public, epoch, n, &offer).unwrap();
        assert_eq!(bucket, handshake_bucket(&recipient_pk_hash(&bob.public), epoch, n));
        // A row for another recipient is put in Bob's bucket, as a bucket-mate's would be.
        let (_, foreign, _) = seal_first_contact(&carol.public, epoch, n, &offer).unwrap();

        let dir = |order: [&[u8; HANDSHAKE_ROW_BYTES]; 2]| {
            let mut d = DeadDropPirDirectory::with_row_bytes(epoch, n, rows, HANDSHAKE_ROW_BYTES).unwrap();
            for r in order {
                d.deposit(bucket, r).unwrap();
            }
            assert_eq!(
                d.deposit(bucket, &[0u8; DISCOVERY_ROW_BYTES]),
                Err(DeadDropError::QueryLength { have: DISCOVERY_ROW_BYTES, want: HANDSHAKE_ROW_BYTES })
            );
            d.freeze().unwrap()
        };
        let (f0, f1) = (dir([&row, &foreign]), dir([&foreign, &row]));
        assert_eq!(f0.digest(), f1.digest());

        let [q0, q1] = discovery_pir_bodies(epoch, n, bucket, &mut rng).unwrap();
        let a0 = dpf_answer(f0.board(), &DpfKey::from_bytes(&q0[8..]).unwrap()).unwrap();
        let a1 = dpf_answer(f1.board(), &DpfKey::from_bytes(&q1[8..]).unwrap()).unwrap();
        let got = bucket_rows_of(epoch, rows, HANDSHAKE_ROW_BYTES, &xor_reconstruct(&a0, &a1)).unwrap();

        let opened = open_first_contacts(&bob, epoch, n, &got);
        assert_eq!(opened, vec![OpenedFirstContact { offer: offer.clone(), channel_secret: alice_secret }]);
        // Carol's key opens nothing from Bob's capsule and opens only the row sealed to Carol.
        assert!(open_first_contacts(&carol, epoch, n, &row).is_empty());
        assert_eq!(open_first_contacts(&carol, epoch, n, &got).len(), 1);
        // Another epoch binds nothing, and a flipped ciphertext bit is skipped.
        assert!(open_first_contacts(&bob, epoch + 1, n, &got).is_empty());
        let mut bent = row;
        bent[HANDSHAKE_CAPSULE + 3] ^= 1;
        assert!(open_first_contacts(&bob, epoch, n, &bent).is_empty());

        // The capsule's secret is an ordinary channel secret from here on.
        let to_bob = BushelDiscoveryDrop::new(&alice_secret, b"offerer->recipient");
        let at_bob = BushelDiscoveryDrop::new(&opened[0].channel_secret, b"offerer->recipient");
        let (b, sealed) = to_bob.seal_row(epoch + 1, 64, &note(3), &mut rng).unwrap();
        assert_eq!(at_bob.open_bucket(epoch + 1, b, &sealed), vec![note(3)]);

        let too_big = FirstContactOffer { body: vec![0; HANDSHAKE_OFFER_BODY_MAX + 1], ..offer };
        assert!(seal_first_contact(&bob.public, epoch, n, &too_big).is_err());
    }

    /// Each replica's share is independent of the bucket: its selection bit at the true bucket is
    /// as often 0 as 1, and its bodies have one fixed length whatever the target.
    #[test]
    fn each_replica_view_is_independent_of_the_bucket() {
        let mut rng = os_rng();
        let n = 64usize;
        let trials = 400usize;
        for target in [3u32, 41] {
            let mut ones = [[0usize; 2]; 2];
            for _ in 0..trials {
                let bodies = discovery_pir_bodies(5, n, target, &mut rng).unwrap();
                let mut sel = Vec::new();
                for (s, body) in bodies.iter().enumerate() {
                    assert_eq!(body.len(), bodies[0].len());
                    let bits = dpf_eval_all(&DpfKey::from_bytes(&body[8..]).unwrap());
                    let bit = |i: u32| (bits[i as usize / 8] >> (i % 8)) & 1;
                    ones[s][0] += usize::from(bit(target));
                    ones[s][1] += usize::from(bit(if target == 3 { 41 } else { 3 }));
                    sel.push(bits);
                }
                let x = xor_reconstruct(&sel[0], &sel[1]);
                for i in 0..n as u32 {
                    assert_eq!((x[i as usize / 8] >> (i % 8)) & 1, u8::from(i == target));
                }
            }
            for share in ones {
                for count in share {
                    assert!((140..=260).contains(&count), "share bit frequency {count}/{trials}");
                }
            }
        }
    }
}
