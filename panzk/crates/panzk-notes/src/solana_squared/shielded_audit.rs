// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scoped Read-Only `vk_audit` Viewing Keys (`DRGPOOL5/VIEW-AUDIT/v1`) and settled-pool
//! provenance checks, bit-identical to Lean `PanZk.Pool.Pool5JoinSplitAndPoi` and
//! `panzk-passkey::prf_custody::ScopedViewingKey`.
//!
//! Security boundary (and what each proof covers):
//! - `vk_audit_root = TurboSHAKE256_0x1F("DRGPOOL5/VIEW-AUDIT/v1" || master_secret)[0..32]` is
//!   domain-separated from spend keys (`"DRGPOOL5/SPEND/v1"` / `"DRGPOOL5/SPEND-KEY/v1"`).
//!   Lean's `tooth_viewing_key_cannot_derive_nullifier` establishes domain separation / collision
//!   resistance when substituting `vk_audit` for `sk_spend` in the nullifier hash; non-export of
//!   `sk_spend` and scope enforcement are structural Rust invariants of [`ScopedAuditKey`] verified
//!   by unit and adversarial tests.
//! - Sealing uses a **Synthetic-IV (SIV) hedged 192-bit nonce** (`seal_entry` / [`AuditSealer`])
//!   mixing `(vk_audit, scope_id, csprng_entropy, counter, plaintext)` so distinct plaintexts
//!   never reuse an XOR keystream even under accidental caller entropy reuse, and [`AuditSealer`]
//!   additionally refuses repeated nonces explicitly.
//! - [`AuditEntry::verify_wallet_provenance`] checks ONLY wallet-asserted note preimage and
//!   `owner_root` consistency; it does **not** establish L1 membership or Proof-of-Innocence.
//!   Call [`AuditEntry::verify_against_settled_pool`] to check `pool_scope`, `leaf_idx`, and
//!   depth-12 quad Merkle membership against a settled pool root.

use std::collections::BTreeSet;

use dreggference_wire::pool5::{
    DrgPool5Note, POOL5_NOTE_PREIMAGE_LEN, POOL5_NOTE_TAG, POOL5_QUAD_DEPTH, pool5_owner_root,
};
use dreggference_wire::pool_spend::{QuadStep, quad_path_root};
use dsig_field::keccak::TurboShake256;
use zeroize::{Zeroize, Zeroizing};

use super::shielded_note::Hash;

/// RFC 9861 `TurboSHAKE256` domain byte shared with `PanZk.Pool.Pool5JoinSplitAndPoi` and `prf_custody`.
pub const AUDIT_TURBOSHAKE_DOMAIN: u8 = 0x1F;
/// Exact `22 B` domain tag matching `PanZk.Pool.Pool5JoinSplitAndPoi.viewAuditTag`.
pub const VIEW_AUDIT_KEY_TAG: &[u8] = b"DRGPOOL5/VIEW-AUDIT/v1";
/// Exact `22 B` domain tag matching `panzk_passkey::prf_custody::VIEW_AUDIT_SCOPE_TAG`.
pub const VIEW_AUDIT_SCOPE_TAG: &[u8] = b"DRGPOOL5/VIEW-SCOPE/v1";
/// Exact `21 B` domain tag matching `panzk_passkey::prf_custody::VIEW_AUDIT_LOG_TAG`.
pub const VIEW_AUDIT_LOG_TAG: &[u8] = b"DRGPOOL5/AUDIT-LOG/v1";
/// Domain tag for Synthetic-IV (SIV) hedged 192-bit audit sealing nonces.
pub const AUDIT_SIV_NONCE_TAG: &[u8] = b"DRGPOOL5/AUDIT-SIV-NONCE/v1";
/// Exact `8 B` wire magic matching `panzk_passkey::prf_custody::AUDIT_HISTORY_MAGIC`.
pub const AUDIT_HISTORY_MAGIC: &[u8; 8] = b"DRGAHST2";
/// Nonce byte width (`24 B`).
pub const AUDIT_NONCE_BYTES: usize = 24;
/// Maximum memo bytes carried inside one sealed audit entry.
pub const MAX_AUDIT_MEMO_BYTES: usize = 4_094;

fn ct_eq_32(a: &[u8; 32], b: &[u8; 32]) -> bool {
    let mut diff = 0u8;
    for i in 0..32 {
        diff |= a[i] ^ b[i];
    }
    diff == 0
}

fn tshake_into(parts: &[&[u8]], out: &mut [u8]) {
    let mut xof = TurboShake256::new(AUDIT_TURBOSHAKE_DOMAIN);
    for p in parts {
        xof.absorb(p);
    }
    xof.squeeze(out);
}

fn tshake32(parts: &[&[u8]]) -> Hash {
    let mut out = [0u8; 32];
    tshake_into(parts, &mut out);
    out
}

/// Derive the `32 B` read-only audit viewing key root `vk_audit_root` matching Lean
/// `PanZk.Pool.Pool5JoinSplitAndPoi.vkAuditFromPrf` and `prf_custody::derive_vk_audit_root`.
pub fn derive_vk_audit_root(master_secret: &Hash) -> Zeroizing<Hash> {
    Zeroizing::new(tshake32(&[VIEW_AUDIT_KEY_TAG, master_secret]))
}

/// Direction of a disclosed shielded note event in an auditor/tax export.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u8)]
pub enum AuditDirection {
    Incoming = 0,
    Outgoing = 1,
}

impl AuditDirection {
    pub const fn from_byte(b: u8) -> Option<Self> {
        match b {
            0 => Some(Self::Incoming),
            1 => Some(Self::Outgoing),
            _ => None,
        }
    }
}

/// Scope restricting a read-only [`ScopedAuditKey`] to one auditor/tax-tool identifier,
/// inclusive epoch range `[epoch_start, epoch_end]`, and incoming/outgoing permissions.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AuditScope {
    pub scope_id: Hash,
    pub epoch_start: u64,
    pub epoch_end: u64,
    pub allow_incoming: bool,
    pub allow_outgoing: bool,
}

impl AuditScope {
    pub fn validate(&self) -> Result<(), String> {
        if ct_eq_32(&self.scope_id, &[0u8; 32]) {
            return Err("viewing key scope_id must be non-zero".into());
        }
        if self.epoch_start > self.epoch_end {
            return Err("viewing key epoch_start exceeds epoch_end".into());
        }
        if !self.allow_incoming && !self.allow_outgoing {
            return Err("viewing key scope must permit incoming, outgoing, or both".into());
        }
        Ok(())
    }

    pub fn permits(&self, epoch: u64, direction: AuditDirection) -> bool {
        epoch >= self.epoch_start
            && epoch <= self.epoch_end
            && match direction {
                AuditDirection::Incoming => self.allow_incoming,
                AuditDirection::Outgoing => self.allow_outgoing,
            }
    }
}

/// Authenticated incoming or outgoing `DRGPOOL5` note record selectively disclosed
/// under a [`ScopedAuditKey`] (redacted `Debug`, zeroized on drop).
#[derive(Clone, PartialEq, Eq)]
pub struct AuditEntry {
    pub direction: AuditDirection,
    pub epoch: u64,
    pub leaf_idx: u64,
    pub pool_scope: Hash,
    pub note_cm: Hash,
    pub guardian_policy_root: Hash,
    pub poi_link_commit: Hash,
    pub note_preimage: [u8; POOL5_NOTE_PREIMAGE_LEN],
    pub memo: Vec<u8>,
}

impl core::fmt::Debug for AuditEntry {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("AuditEntry")
            .field("direction", &self.direction)
            .field("epoch", &self.epoch)
            .field("leaf_idx", &self.leaf_idx)
            .field("note_cm", &self.note_cm)
            .field("note_preimage", &"<redacted>")
            .field("memo_len", &self.memo.len())
            .finish()
    }
}

impl Drop for AuditEntry {
    fn drop(&mut self) {
        self.note_preimage.zeroize();
        self.memo.zeroize();
    }
}

fn quad_path_leaf_index(path: &[QuadStep]) -> Result<u64, String> {
    if path.len() != POOL5_QUAD_DEPTH {
        return Err("quad Merkle path depth mismatch".into());
    }
    let mut idx = 0u64;
    for (level, step) in path.iter().enumerate() {
        if step.position > 3 {
            return Err("quad Merkle step position out of range".into());
        }
        idx |= u64::from(step.position) << (2 * level);
    }
    Ok(idx)
}

impl AuditEntry {
    pub const FIXED_LEN: usize = 1 + 8 + 8 + 32 * 4 + POOL5_NOTE_PREIMAGE_LEN + 4;

    /// Decode the `DRGPOOL5` note from `self.note_preimage`.
    pub fn note(&self) -> Option<DrgPool5Note> {
        DrgPool5Note::from_preimage(&self.note_preimage)
    }

    /// Verify **wallet-asserted** note preimage and `owner_root` consistency only:
    /// checks `note_preimage` begins with `"DRGPN5\x01"`, hashes to `self.note_cm`, commits to
    /// `pool5_owner_root(pk_prf, &self.guardian_policy_root)`, and carries non-zero `pool_scope`
    /// and `poi_link_commit`.
    ///
    /// **Does NOT check L1 membership or Proof-of-Innocence**: use
    /// [`Self::verify_against_settled_pool`] to verify `leaf_idx`, `pool_scope`, and Merkle
    /// inclusion against a settled pool root.
    pub fn verify_wallet_provenance(&self, pk_prf: &Hash) -> Result<(), String> {
        if &self.note_preimage[0..7] != POOL5_NOTE_TAG {
            return Err("audit history note_preimage missing canonical DRGPN5\\x01 prefix".into());
        }
        if ct_eq_32(&self.pool_scope, &[0u8; 32]) || ct_eq_32(&self.poi_link_commit, &[0u8; 32]) {
            return Err("audit history pool_scope and poi_link_commit must be non-zero".into());
        }
        let expected_cm = tshake32(&[&self.note_preimage]);
        if !ct_eq_32(&expected_cm, &self.note_cm) {
            return Err("audit history note_cm does not match TurboSHAKE256(note_preimage)".into());
        }
        let note_owner_root: &[u8; 32] = self.note_preimage[47..79].try_into().expect("32 bytes");
        let expected_owner = pool5_owner_root(pk_prf, &self.guardian_policy_root);
        if !ct_eq_32(&expected_owner, note_owner_root) {
            return Err("audit history owner_root does not match (pk_prf, guardian_policy_root)".into());
        }
        Ok(())
    }

    /// Backwards-compatible alias for [`Self::verify_wallet_provenance`].
    pub fn verify_provenance(&self, pk_prf: &Hash) -> Result<(), String> {
        self.verify_wallet_provenance(pk_prf)
    }

    /// Verify that a decrypted wallet-asserted [`AuditEntry`] actually corresponds to a settled
    /// note in `expected_pool_scope` at `self.leaf_idx` under `settled_root` via its depth-12
    /// quad Merkle opening `quad_path`.
    pub fn verify_against_settled_pool(
        &self,
        pk_prf: &Hash,
        expected_pool_scope: &Hash,
        settled_root: &Hash,
        quad_path: &[QuadStep],
    ) -> Result<(), String> {
        self.verify_wallet_provenance(pk_prf)?;
        if !ct_eq_32(&self.pool_scope, expected_pool_scope) {
            return Err("audit entry pool_scope does not match settled pool".into());
        }
        let path_idx = quad_path_leaf_index(quad_path)?;
        if path_idx != self.leaf_idx {
            return Err("audit entry leaf_idx does not match Merkle opening index".into());
        }
        let computed_root = quad_path_root(&self.note_cm, quad_path);
        if !ct_eq_32(&computed_root, settled_root) {
            return Err("audit entry note_cm is not included in settled pool root".into());
        }
        Ok(())
    }

    pub fn encode(&self) -> Result<Vec<u8>, String> {
        if self.memo.len() > MAX_AUDIT_MEMO_BYTES {
            return Err("audit history entry memo exceeds maximum length".into());
        }
        let mut out = Vec::with_capacity(Self::FIXED_LEN + self.memo.len());
        out.push(self.direction as u8);
        out.extend_from_slice(&self.epoch.to_le_bytes());
        out.extend_from_slice(&self.leaf_idx.to_le_bytes());
        out.extend_from_slice(&self.pool_scope);
        out.extend_from_slice(&self.note_cm);
        out.extend_from_slice(&self.guardian_policy_root);
        out.extend_from_slice(&self.poi_link_commit);
        out.extend_from_slice(&self.note_preimage);
        out.extend_from_slice(&(self.memo.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.memo);
        Ok(out)
    }

    pub fn decode(bytes: &[u8]) -> Result<Self, String> {
        if bytes.len() < Self::FIXED_LEN {
            return Err("truncated audit history entry".into());
        }
        let direction =
            AuditDirection::from_byte(bytes[0]).ok_or("invalid audit note direction byte")?;
        let epoch = u64::from_le_bytes(bytes[1..9].try_into().expect("8 bytes"));
        let leaf_idx = u64::from_le_bytes(bytes[9..17].try_into().expect("8 bytes"));
        let pool_scope: Hash = bytes[17..49].try_into().expect("32 bytes");
        let note_cm: Hash = bytes[49..81].try_into().expect("32 bytes");
        let guardian_policy_root: Hash = bytes[81..113].try_into().expect("32 bytes");
        let poi_link_commit: Hash = bytes[113..145].try_into().expect("32 bytes");
        let note_preimage: [u8; POOL5_NOTE_PREIMAGE_LEN] =
            bytes[145..280].try_into().expect("135 bytes");
        let memo_len = u32::from_le_bytes(bytes[280..284].try_into().expect("4 bytes")) as usize;
        if memo_len > MAX_AUDIT_MEMO_BYTES || bytes.len() != Self::FIXED_LEN + memo_len {
            return Err("audit history entry length mismatch".into());
        }
        Ok(Self {
            direction,
            epoch,
            leaf_idx,
            pool_scope,
            note_cm,
            guardian_policy_root,
            poi_link_commit,
            note_preimage,
            memo: bytes[Self::FIXED_LEN..].to_vec(),
        })
    }
}

/// Exportable read-only scoped viewing key (`vk_audit`, byte-compatible with `prf_custody::ScopedViewingKey`).
///
/// Structurally holds ZERO `sk_spend` or `nk_view` material.
#[derive(Clone)]
pub struct ScopedAuditKey {
    vk_audit: Zeroizing<Hash>,
    pub scope: AuditScope,
    pub pk_prf: Hash,
    pub dir_id: Hash,
}

impl core::fmt::Debug for ScopedAuditKey {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("ScopedAuditKey")
            .field("vk_audit", &"<redacted>")
            .field("scope", &self.scope)
            .field("pk_prf", &self.pk_prf)
            .field("dir_id", &self.dir_id)
            .finish()
    }
}

impl ScopedAuditKey {
    pub const MAX_HISTORY_CIPHERTEXT: usize = AuditEntry::FIXED_LEN + MAX_AUDIT_MEMO_BYTES;

    /// Derive a scoped read-only viewing key from `vk_audit_root`.
    pub fn derive_from_root(
        vk_audit_root: &Hash,
        scope: AuditScope,
        pk_prf: Hash,
        dir_id: Hash,
    ) -> Result<Self, String> {
        scope.validate()?;
        let es = scope.epoch_start.to_le_bytes();
        let ee = scope.epoch_end.to_le_bytes();
        let flags = [u8::from(scope.allow_incoming), u8::from(scope.allow_outgoing)];
        let vk = tshake32(&[
            VIEW_AUDIT_SCOPE_TAG,
            vk_audit_root,
            &scope.scope_id,
            &es,
            &ee,
            &flags,
        ]);
        Self::from_exported(vk, scope, pk_prf, dir_id)
    }

    /// Reconstruct a read-only viewing key from exported `vk_audit` bytes (requires zero `sk_spend`).
    pub fn from_exported(
        vk_audit: Hash,
        scope: AuditScope,
        pk_prf: Hash,
        dir_id: Hash,
    ) -> Result<Self, String> {
        scope.validate()?;
        if ct_eq_32(&vk_audit, &[0u8; 32]) {
            return Err("vk_audit must be non-zero".into());
        }
        Ok(Self {
            vk_audit: Zeroizing::new(vk_audit),
            scope,
            pk_prf,
            dir_id,
        })
    }

    pub fn vk_audit(&self) -> &Hash {
        &self.vk_audit
    }

    /// Derive a Synthetic-IV (SIV) hedged 192-bit nonce from `(vk_audit, scope_id, entropy, counter, encoded_entry)`.
    /// Distinct plaintexts (e.g. different memos or leaf indices) yield cryptographically independent
    /// nonces and keystreams even if a caller accidentally reuses `entropy`.
    fn siv_nonce(
        &self,
        entropy: &[u8; 32],
        counter: u64,
        encoded_entry: &[u8],
    ) -> Result<[u8; AUDIT_NONCE_BYTES], String> {
        if ct_eq_32(entropy, &[0u8; 32]) {
            return Err("audit sealing entropy must be non-zero".into());
        }
        let mut nonce = [0u8; AUDIT_NONCE_BYTES];
        let ctr = counter.to_le_bytes();
        let len = (encoded_entry.len() as u64).to_le_bytes();
        tshake_into(
            &[
                AUDIT_SIV_NONCE_TAG,
                &*self.vk_audit,
                &self.scope.scope_id,
                entropy,
                &ctr,
                &len,
                encoded_entry,
            ],
            &mut nonce,
        );
        if nonce.iter().all(|&b| b == 0) {
            nonce[0] = 1;
        }
        Ok(nonce)
    }

    /// Primary safe sealing API: derives an SIV-hedged 192-bit nonce from fresh caller entropy
    /// and the serialized entry plaintext, preventing XOR keystream reuse across distinct
    /// plaintexts even under accidental entropy repetition.
    pub fn seal_entry(&self, entry: &AuditEntry, csprng_entropy: &[u8; 32]) -> Result<Vec<u8>, String> {
        self.seal_entry_siv(entry, csprng_entropy, 0)
    }

    fn seal_entry_siv(
        &self,
        entry: &AuditEntry,
        csprng_entropy: &[u8; 32],
        counter: u64,
    ) -> Result<Vec<u8>, String> {
        self.scope.validate()?;
        if !self.scope.permits(entry.epoch, entry.direction) {
            return Err("audit history entry outside viewing key epoch or direction scope".into());
        }
        entry.verify_wallet_provenance(&self.pk_prf)?;
        let pt = Zeroizing::new(entry.encode()?);
        let nonce = self.siv_nonce(csprng_entropy, counter, &pt)?;
        self.seal_encoded_with_nonce(entry, &pt, &nonce)
    }

    fn seal_encoded_with_nonce(
        &self,
        entry: &AuditEntry,
        pt: &[u8],
        nonce: &[u8; AUDIT_NONCE_BYTES],
    ) -> Result<Vec<u8>, String> {
        if nonce.iter().all(|&b| b == 0) {
            return Err("audit sealing nonce must be non-zero".into());
        }
        let dir_b = [entry.direction as u8];
        let epoch_le = entry.epoch.to_le_bytes();
        let mut stream = Zeroizing::new(vec![0u8; pt.len()]);
        tshake_into(
            &[
                VIEW_AUDIT_LOG_TAG,
                b"ENC",
                AUDIT_HISTORY_MAGIC,
                &*self.vk_audit,
                &self.scope.scope_id,
                nonce,
                &dir_b,
                &epoch_le,
                &entry.note_cm,
            ],
            &mut stream,
        );
        let mut ct = Vec::with_capacity(pt.len());
        for (&p, &k) in pt.iter().zip(stream.iter()) {
            ct.push(p ^ k);
        }
        let len_le = (ct.len() as u64).to_le_bytes();
        let mac = tshake32(&[
            VIEW_AUDIT_LOG_TAG,
            b"MAC",
            AUDIT_HISTORY_MAGIC,
            &*self.vk_audit,
            &self.scope.scope_id,
            nonce,
            &dir_b,
            &epoch_le,
            &entry.note_cm,
            &len_le,
            &ct,
        ]);
        let mut out =
            Vec::with_capacity(8 + AUDIT_NONCE_BYTES + 1 + 8 + 32 + 4 + ct.len() + 32);
        out.extend_from_slice(AUDIT_HISTORY_MAGIC);
        out.extend_from_slice(nonce);
        out.push(entry.direction as u8);
        out.extend_from_slice(&epoch_le);
        out.extend_from_slice(&entry.note_cm);
        out.extend_from_slice(&(ct.len() as u32).to_le_bytes());
        out.extend_from_slice(&ct);
        out.extend_from_slice(&mac);
        Ok(out)
    }

    /// Authenticate, decrypt, scope-check, and check wallet-asserted provenance of a `DRGAHST2`
    /// sealed entry using ONLY `vk_audit` (zero `sk_spend`).
    ///
    /// Note: this authenticates that the holder of `vk_audit` sealed this entry and that
    /// `note_preimage` hashes to `note_cm` under `(pk_prf, guardian_policy_root)`. Call
    /// [`AuditEntry::verify_against_settled_pool`] to verify L1 / settled-pool membership.
    pub fn open_entry(&self, sealed: &[u8]) -> Result<AuditEntry, String> {
        self.scope.validate()?;
        const PRE: usize = 8 + AUDIT_NONCE_BYTES;
        const HDR: usize = PRE + 1 + 8 + 32 + 4;
        if sealed.len() < HDR + 32 || &sealed[0..8] != AUDIT_HISTORY_MAGIC {
            return Err("truncated or unversioned DRGAHST2 sealed audit history entry".into());
        }
        let nonce: &[u8; AUDIT_NONCE_BYTES] = sealed[8..PRE].try_into().expect("24 bytes");
        if nonce.iter().all(|&b| b == 0) {
            return Err("sealed audit history nonce must be non-zero".into());
        }
        let dir = AuditDirection::from_byte(sealed[PRE]).ok_or("invalid sealed audit direction")?;
        let epoch = u64::from_le_bytes(sealed[PRE + 1..PRE + 9].try_into().expect("8 bytes"));
        let note_cm: Hash = sealed[PRE + 9..PRE + 41].try_into().expect("32 bytes");
        let ct_len = u32::from_le_bytes(sealed[PRE + 41..HDR].try_into().expect("4 bytes")) as usize;
        if ct_len < AuditEntry::FIXED_LEN || ct_len > Self::MAX_HISTORY_CIPHERTEXT {
            return Err("sealed audit history ciphertext length out of bounds".into());
        }
        let expected_total = HDR
            .checked_add(ct_len)
            .and_then(|n| n.checked_add(32))
            .ok_or("sealed audit history length overflow")?;
        if sealed.len() != expected_total {
            return Err("sealed audit history entry length mismatch".into());
        }
        if !self.scope.permits(epoch, dir) {
            return Err("sealed audit entry outside viewing key scope".into());
        }
        let ct = &sealed[HDR..HDR + ct_len];
        let tag: Hash = sealed[HDR + ct_len..].try_into().expect("32 bytes");
        let dir_b = [dir as u8];
        let epoch_le = epoch.to_le_bytes();
        let len_le = (ct_len as u64).to_le_bytes();
        let expected_mac = tshake32(&[
            VIEW_AUDIT_LOG_TAG,
            b"MAC",
            AUDIT_HISTORY_MAGIC,
            &*self.vk_audit,
            &self.scope.scope_id,
            nonce,
            &dir_b,
            &epoch_le,
            &note_cm,
            &len_le,
            ct,
        ]);
        if !ct_eq_32(&tag, &expected_mac) {
            return Err("audit history MAC verification failed".into());
        }
        let mut stream = Zeroizing::new(vec![0u8; ct_len]);
        tshake_into(
            &[
                VIEW_AUDIT_LOG_TAG,
                b"ENC",
                AUDIT_HISTORY_MAGIC,
                &*self.vk_audit,
                &self.scope.scope_id,
                nonce,
                &dir_b,
                &epoch_le,
                &note_cm,
            ],
            &mut stream,
        );
        let mut pt = Zeroizing::new(Vec::with_capacity(ct_len));
        for (&c, &k) in ct.iter().zip(stream.iter()) {
            pt.push(c ^ k);
        }
        let entry = AuditEntry::decode(&pt)?;
        if entry.direction != dir || entry.epoch != epoch || !ct_eq_32(&entry.note_cm, &note_cm) {
            return Err("audit history header/body binding mismatch".into());
        }
        entry.verify_wallet_provenance(&self.pk_prf)?;
        Ok(entry)
    }
}

/// Stateful audit log sealer enforcing monotone counters and strict one-use nonce uniqueness.
pub struct AuditSealer {
    key: ScopedAuditKey,
    counter: u64,
    used_nonces: BTreeSet<[u8; AUDIT_NONCE_BYTES]>,
}

impl AuditSealer {
    pub fn new(key: ScopedAuditKey) -> Self {
        Self { key, counter: 0, used_nonces: BTreeSet::new() }
    }

    pub fn key(&self) -> &ScopedAuditKey {
        &self.key
    }

    /// Seal `entry` with a monotone-counter SIV-hedged nonce, refusing any duplicate nonce.
    pub fn seal(&mut self, entry: &AuditEntry, csprng_entropy: &[u8; 32]) -> Result<Vec<u8>, String> {
        self.key.scope.validate()?;
        if !self.key.scope.permits(entry.epoch, entry.direction) {
            return Err("audit history entry outside viewing key epoch or direction scope".into());
        }
        entry.verify_wallet_provenance(&self.key.pk_prf)?;
        let pt = Zeroizing::new(entry.encode()?);
        let next_counter = self.counter.checked_add(1).ok_or("audit sealer counter overflow")?;
        let nonce = self.key.siv_nonce(csprng_entropy, next_counter, &pt)?;
        if !self.used_nonces.insert(nonce) {
            return Err("audit sealing nonce reuse refused".into());
        }
        self.counter = next_counter;
        self.key.seal_encoded_with_nonce(entry, &pt, &nonce)
    }

    /// Seal `entry` with an explicit caller nonce, strictly refusing reuse of any previously
    /// issued nonce in this sealer's history.
    pub fn seal_with_checked_nonce(
        &mut self,
        entry: &AuditEntry,
        nonce: &[u8; AUDIT_NONCE_BYTES],
    ) -> Result<Vec<u8>, String> {
        self.key.scope.validate()?;
        if nonce.iter().all(|&b| b == 0) {
            return Err("audit sealing nonce must be non-zero".into());
        }
        if !self.key.scope.permits(entry.epoch, entry.direction) {
            return Err("audit history entry outside viewing key epoch or direction scope".into());
        }
        entry.verify_wallet_provenance(&self.key.pk_prf)?;
        if self.used_nonces.contains(nonce) {
            return Err("audit sealing nonce reuse refused".into());
        }
        let pt = Zeroizing::new(entry.encode()?);
        let sealed = self.key.seal_encoded_with_nonce(entry, &pt, nonce)?;
        self.used_nonces.insert(*nonce);
        Ok(sealed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use dreggference_wire::pool5::{SparsePool5Tree, pool5_nullifier, pool5_pk_prf};

    #[test]
    fn vk_audit_scoping_siv_nonces_settled_pool_and_non_spendability() {
        let master = [0x42u8; 32];
        let sk_spend = tshake32(&[b"DRGPOOL5/SPEND/v1", &master]);
        let pk_prf = pool5_pk_prf(&sk_spend);
        let root = derive_vk_audit_root(&master);
        assert_ne!(*root, sk_spend);

        let scope = AuditScope {
            scope_id: [0xA1u8; 32],
            epoch_start: 10,
            epoch_end: 20,
            allow_incoming: true,
            allow_outgoing: false,
        };
        let key = ScopedAuditKey::derive_from_root(&root, scope, pk_prf, [0xD1u8; 32]).unwrap();
        let guard = [0x55u8; 32];
        let owner = pool5_owner_root(&pk_prf, &guard);
        let note = DrgPool5Note::standard([0u8; 32], 123_456, owner, [0x77u8; 24]);
        let cm = note.commitment();
        let pool_scope = [0x99u8; 32];

        // Build a real settled pool tree containing `cm` at leaf 2.
        let mut tree = SparsePool5Tree::new(POOL5_QUAD_DEPTH).unwrap();
        tree.insert([0x11u8; 32]).unwrap();
        tree.insert([0x22u8; 32]).unwrap();
        let (leaf_idx, settled_root) = tree.insert(cm).unwrap();
        assert_eq!(leaf_idx, 2);
        let (path, root_check) = tree.opening(leaf_idx).unwrap();
        assert_eq!(root_check, settled_root);

        // Domain-separation check (matching Lean `tooth_viewing_key_cannot_derive_nullifier`):
        assert_ne!(
            pool5_nullifier(key.vk_audit(), &cm, u64::from(leaf_idx), &pool_scope),
            pool5_nullifier(&sk_spend, &cm, u64::from(leaf_idx), &pool_scope)
        );
        assert_ne!(pool5_owner_root(&pool5_pk_prf(key.vk_audit()), &guard), owner);

        let entry = AuditEntry {
            direction: AuditDirection::Incoming,
            epoch: 15,
            leaf_idx: u64::from(leaf_idx),
            pool_scope,
            note_cm: cm,
            guardian_policy_root: guard,
            poi_link_commit: [0xBBu8; 32],
            note_preimage: note.preimage(),
            memo: b"Q4 incoming deposit".to_vec(),
        };

        // PW-4 control 1: zero entropy refused; SIV-hedged sealing derives distinct nonces for
        // distinct plaintexts even if caller accidentally reuses entropy (no XOR keystream leak!).
        assert!(key.seal_entry(&entry, &[0u8; 32]).is_err());
        let mut entry_alt_memo = entry.clone();
        entry_alt_memo.memo = b"Q4 DIFFERENT MEMO!!".to_vec();
        assert_eq!(entry.memo.len(), entry_alt_memo.memo.len());
        let s1 = key.seal_entry(&entry, &[0x33u8; 32]).unwrap();
        let s2 = key.seal_entry(&entry_alt_memo, &[0x33u8; 32]).unwrap();
        assert_ne!(&s1[8..32], &s2[8..32], "SIV must derive distinct nonces for distinct memos");
        const HDR: usize = 8 + AUDIT_NONCE_BYTES + 1 + 8 + 32 + 4;
        let ct1 = &s1[HDR..s1.len() - 32];
        let ct2 = &s2[HDR..s2.len() - 32];
        let pt1 = entry.encode().unwrap();
        let pt2 = entry_alt_memo.encode().unwrap();
        let ct_xor: Vec<u8> = ct1.iter().zip(ct2).map(|(a, b)| a ^ b).collect();
        let pt_xor: Vec<u8> = pt1.iter().zip(&pt2).map(|(a, b)| a ^ b).collect();
        assert_ne!(ct_xor, pt_xor, "SIV must never reuse XOR keystream across distinct memos");

        // PW-4 control 2: AuditSealer explicitly refuses repeated caller nonces AND increments
        // nonces even when re-sealing identical plaintexts.
        let mut sealer = AuditSealer::new(key.clone());
        let first_a = sealer.seal(&entry, &[0x44u8; 32]).unwrap();
        let first_b = sealer.seal(&entry, &[0x44u8; 32]).unwrap();
        assert_ne!(&first_a[8..32], &first_b[8..32], "countered sealer never reuses nonce");
        assert!(sealer.seal_with_checked_nonce(&entry, &[0x12u8; 24]).is_ok());
        assert!(
            sealer.seal_with_checked_nonce(&entry_alt_memo, &[0x12u8; 24]).is_err(),
            "explicit nonce reuse must be refused"
        );

        // Read-only auditor opens with exported `vk_audit` alone (no `sk_spend`!) and verifies
        // against the real settled pool root.
        let auditor =
            ScopedAuditKey::from_exported(*key.vk_audit(), scope, pk_prf, [0xD1u8; 32]).unwrap();
        let opened = auditor.open_entry(&s1).unwrap();
        assert_eq!(opened.note().unwrap(), note);
        assert_eq!(opened.memo, b"Q4 incoming deposit");
        assert!(opened.verify_against_settled_pool(&pk_prf, &pool_scope, &settled_root, &path).is_ok());

        // PW-5 control: a validly-MACed audit entry with a fabricated `leaf_idx` OR fabricated
        // `pool_scope` passes wallet-asserted `open_entry`, and MUST be refused by
        // `verify_against_settled_pool`!
        let mut fab_leaf = entry.clone();
        fab_leaf.leaf_idx = 99;
        let sealed_fab_leaf = sealer.seal(&fab_leaf, &[0x55u8; 32]).unwrap();
        let opened_fab_leaf = auditor.open_entry(&sealed_fab_leaf).unwrap();
        assert!(
            opened_fab_leaf
                .verify_against_settled_pool(&pk_prf, &pool_scope, &settled_root, &path)
                .is_err(),
            "fabricated leaf_idx must be refused against settled pool"
        );
        let mut fab_scope = entry.clone();
        fab_scope.pool_scope = [0xEEu8; 32];
        let sealed_fab_scope = sealer.seal(&fab_scope, &[0x56u8; 32]).unwrap();
        let opened_fab_scope = auditor.open_entry(&sealed_fab_scope).unwrap();
        assert!(
            opened_fab_scope
                .verify_against_settled_pool(&pk_prf, &pool_scope, &settled_root, &path)
                .is_err(),
            "fabricated pool_scope must be refused against settled pool"
        );

        // Scope & tamper refusals:
        let mut late = entry.clone();
        late.epoch = 21;
        assert!(key.seal_entry(&late, &[0x61u8; 32]).is_err());
        let mut outgoing = entry.clone();
        outgoing.direction = AuditDirection::Outgoing;
        assert!(key.seal_entry(&outgoing, &[0x62u8; 32]).is_err());
        let other_scope = AuditScope { scope_id: [0xA2u8; 32], ..scope };
        let other_key =
            ScopedAuditKey::derive_from_root(&root, other_scope, pk_prf, [0xD1u8; 32]).unwrap();
        assert!(other_key.open_entry(&s1).is_err());
        let narrower_auditor = ScopedAuditKey::from_exported(
            *key.vk_audit(),
            AuditScope { epoch_start: 16, epoch_end: 20, ..scope },
            pk_prf,
            [0xD1u8; 32],
        )
        .unwrap();
        assert!(narrower_auditor.open_entry(&s1).is_err());
        let mut tampered = s1.clone();
        tampered[80] ^= 0x01;
        assert!(auditor.open_entry(&tampered).is_err());
    }
}
