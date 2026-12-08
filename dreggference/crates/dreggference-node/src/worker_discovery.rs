// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Post-quantum worker discovery, load-balanced primary selection, and column-shard roster assembly.
//!
//! Workers serve a live `DRGWADV1` [`SignedWorkerAdvert`] over `GET /v1/worker/advert`. The advert is
//! signed conjunctively by the worker's strict Ed448 node identity and its operator-pinned ML-DSA-44
//! key, and binds the cluster, program, model, manifest, endpoint, layer range/bitmap, optional
//! column-shard assignment, price, capacity, load, and chain slot. A [`WorkerClusterDirectory`] accepts
//! an advert only when that signed evidence matches the operator's on-chain `OperatorNodeIdentity`,
//! `OperatorBond`, and `ModelRecord`.

use std::collections::{BTreeMap, BTreeSet};

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_wire::ed448_slash::OperatorNodeIdentity;
use dreggference_wire::mldsa44::{mldsa44_verify, MLDSA44_PK_LEN, MLDSA44_SIG_LEN};
use dreggference_wire::protocol::{ModelRecord, OperatorBond};
use dreggference_wire::receipt::sha256;
use serde::{Deserialize, Serialize};
use solana_address::Address;

use crate::chain::{ChainClient, ChainError};
use crate::channel::{hex_decode_fixed, hex_encode};
use crate::receipt_pq::ReceiptPqKey;

/// Eight-byte canonical wire magic and version of a signed worker advertisement.
pub const WORKER_ADVERT_MAGIC: &[u8; 8] = b"DRGWADV1";
/// RFC 8032 context of the Ed448 half of a worker advert signature.
pub const WORKER_ADVERT_ED448_CTX: &[u8] = b"DRGWADV1";
/// FIPS 204 context of the ML-DSA-44 half of a worker advert signature.
pub const WORKER_ADVERT_MLDSA44_CTX: &[u8] = b"dreggference/worker-advert-v1";
/// Longest endpoint URL carried in an advert.
pub const MAX_ENDPOINT_URL_LEN: usize = 256;
/// Default freshness window for `announced_slot` (about one minute at 400 ms slots).
pub const DEFAULT_MAX_ADVERT_AGE_SLOTS: u64 = 150;
/// Small clock/finality tolerance for an advert apparently slightly ahead of the reader's slot.
pub const MAX_ADVERT_FUTURE_SLOTS: u64 = 10;

fn put_u16(out: &mut Vec<u8>, x: u16) { out.extend_from_slice(&x.to_le_bytes()); }
fn put_u32(out: &mut Vec<u8>, x: u32) { out.extend_from_slice(&x.to_le_bytes()); }
fn put_u64(out: &mut Vec<u8>, x: u64) { out.extend_from_slice(&x.to_le_bytes()); }
fn hex_vec(bytes: &[u8]) -> String { bytes.iter().map(|b| format!("{b:02x}")).collect() }
fn decode_hex_vec(s: &str) -> Result<Vec<u8>, DiscoveryError> {
    if s.len() % 2 != 0 { return Err(DiscoveryError::Malformed("odd hex length")); }
    (0..s.len() / 2)
        .map(|i| u8::from_str_radix(&s[2 * i..2 * i + 2], 16).map_err(|_| DiscoveryError::Malformed("bad hex")))
        .collect()
}

/// Layer shape a worker hosts. `Bitmap` bit `i` means layer `base + i`; it is canonical only when
/// no set bit exceeds 127 and at least one bit is set.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub enum HostedLayers {
    Range { first: u16, count: u16 },
    Bitmap { base: u16, bits: u128 },
}

impl HostedLayers {
    pub fn full_range(count: u16) -> Self { Self::Range { first: 0, count } }
    pub fn contains(&self, layer: u16) -> bool {
        match *self {
            Self::Range { first, count } => layer >= first && layer < first.saturating_add(count),
            Self::Bitmap { base, bits } => layer >= base && layer < base.saturating_add(128) && (bits & (1u128 << (layer - base))) != 0,
        }
    }
    pub fn is_valid(&self) -> bool {
        match *self {
            Self::Range { first, count } => count > 0 && first.checked_add(count).is_some(),
            Self::Bitmap { bits, .. } => bits != 0,
        }
    }
    pub fn max_layer_count(&self) -> u16 {
        match *self {
            Self::Range { count, .. } => count,
            Self::Bitmap { bits, .. } => bits.count_ones() as u16,
        }
    }
    fn encode(&self, out: &mut Vec<u8>) {
        match *self {
            Self::Range { first, count } => { out.push(0); put_u16(out, first); put_u16(out, count); }
            Self::Bitmap { base, bits } => { out.push(1); put_u16(out, base); out.extend_from_slice(&bits.to_le_bytes()); }
        }
    }
}

/// Unsigned fields bound by both worker-advert signatures.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct WorkerAdvertPayload {
    pub cluster_genesis: [u8; 32],
    pub program_id: [u8; 32],
    /// Solana `OperatorBond` owner / `OperatorNodeIdentity.operator` key.
    pub operator_pubkey: [u8; 32],
    pub endpoint_url: String,
    pub model_id: u64,
    pub manifest_root: [u8; 32],
    pub hosted_layers: HostedLayers,
    /// `(shard_index, shard_count)` when this endpoint serves one MDS column shard.
    pub col_shard_assignment: Option<(u16, u16)>,
    pub min_unit_price: u64,
    pub max_packed_rows: u32,
    pub load_permille: u16,
    pub announced_slot: u64,
}

impl WorkerAdvertPayload {
    fn validate(&self) -> Result<(), DiscoveryError> {
        if self.endpoint_url.is_empty() || self.endpoint_url.len() > MAX_ENDPOINT_URL_LEN || self.endpoint_url.bytes().any(|b| b < 0x20 || b == 0x7f) {
            return Err(DiscoveryError::Malformed("endpoint URL empty, oversized, or control-bearing"));
        }
        if !self.hosted_layers.is_valid() { return Err(DiscoveryError::Malformed("empty or overflowing hosted layer set")); }
        if self.load_permille > 1000 { return Err(DiscoveryError::Malformed("load_permille exceeds 1000")); }
        if let Some((shard, count)) = self.col_shard_assignment {
            if count == 0 || shard >= count { return Err(DiscoveryError::Malformed("invalid column-shard assignment")); }
        }
        Ok(())
    }

    fn encode(&self, out: &mut Vec<u8>) {
        out.extend_from_slice(&self.cluster_genesis);
        out.extend_from_slice(&self.program_id);
        out.extend_from_slice(&self.operator_pubkey);
        put_u16(out, self.endpoint_url.len() as u16);
        out.extend_from_slice(self.endpoint_url.as_bytes());
        put_u64(out, self.model_id);
        out.extend_from_slice(&self.manifest_root);
        self.hosted_layers.encode(out);
        match self.col_shard_assignment {
            Some((s, n)) => { out.push(1); put_u16(out, s); put_u16(out, n); }
            None => out.push(0),
        }
        put_u64(out, self.min_unit_price);
        put_u32(out, self.max_packed_rows);
        put_u16(out, self.load_permille);
        put_u64(out, self.announced_slot);
    }
}

/// Canonical signed bytes of a `DRGWADV1` advert (magic, payload, and both verifying keys).
pub fn worker_advert_signing_bytes(
    payload: &WorkerAdvertPayload,
    ed448_pk: &[u8; PUBLIC_KEY_LEN],
    mldsa44_pk: &[u8; MLDSA44_PK_LEN],
) -> Vec<u8> {
    let mut out = Vec::with_capacity(8 + 32 * 4 + MAX_ENDPOINT_URL_LEN + 128);
    out.extend_from_slice(WORKER_ADVERT_MAGIC);
    payload.encode(&mut out);
    out.extend_from_slice(ed448_pk);
    out.extend_from_slice(mldsa44_pk);
    out
}

/// A live worker advertisement signed conjunctively by Ed448 and ML-DSA-44.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SignedWorkerAdvert {
    pub payload: WorkerAdvertPayload,
    pub ed448_pk: [u8; PUBLIC_KEY_LEN],
    pub mldsa44_pk: [u8; MLDSA44_PK_LEN],
    pub ed448_signature: [u8; SIGNATURE_LEN],
    pub mldsa44_signature: [u8; MLDSA44_SIG_LEN],
}

impl SignedWorkerAdvert {
    pub fn sign(payload: WorkerAdvertPayload, ed448_sk: &Ed448SigningKey, pq_key: &ReceiptPqKey) -> Result<Self, DiscoveryError> {
        payload.validate()?;
        let ed448_pk = ed448_sk.verifying_key().0;
        let mldsa44_pk = *pq_key.pk();
        let msg = worker_advert_signing_bytes(&payload, &ed448_pk, &mldsa44_pk);
        let ed448_signature = ed448_sk.sign_ctx(WORKER_ADVERT_ED448_CTX, &msg)
            .map_err(|_| DiscoveryError::Malformed("Ed448 context"))?.0;
        let mldsa44_signature = pq_key.sign_message(&msg, WORKER_ADVERT_MLDSA44_CTX)
            .ok_or(DiscoveryError::Malformed("ML-DSA-44 context"))?;
        Ok(Self { payload, ed448_pk, mldsa44_pk, ed448_signature, mldsa44_signature })
    }

    /// Construct an advert from externally produced signatures (used when the Ed448 secret is held
    /// inside the worker's anti-equivocation signer rather than exposed as a bare key).
    pub fn from_parts(
        payload: WorkerAdvertPayload,
        ed448_pk: [u8; PUBLIC_KEY_LEN],
        mldsa44_pk: [u8; MLDSA44_PK_LEN],
        ed448_signature: [u8; SIGNATURE_LEN],
        mldsa44_signature: [u8; MLDSA44_SIG_LEN],
    ) -> Result<Self, DiscoveryError> {
        payload.validate()?;
        Ok(Self { payload, ed448_pk, mldsa44_pk, ed448_signature, mldsa44_signature })
    }

    pub fn signing_bytes(&self) -> Vec<u8> {
        worker_advert_signing_bytes(&self.payload, &self.ed448_pk, &self.mldsa44_pk)
    }

    pub fn verify_signatures(&self) -> Result<(), DiscoveryError> {
        self.payload.validate()?;
        let vk = Ed448VerifyingKey::from_bytes(self.ed448_pk).map_err(|_| DiscoveryError::InvalidSignature)?;
        let msg = self.signing_bytes();
        vk.verify_ctx_strict(WORKER_ADVERT_ED448_CTX, &msg, &Ed448Signature(self.ed448_signature))
            .map_err(|_| DiscoveryError::InvalidSignature)?;
        if !mldsa44_verify(&self.mldsa44_pk, &msg, WORKER_ADVERT_MLDSA44_CTX, &self.mldsa44_signature) {
            return Err(DiscoveryError::InvalidPqSignature);
        }
        Ok(())
    }

    pub fn mldsa44_pk_hash(&self) -> [u8; 32] { sha256(&[&self.mldsa44_pk]) }

    pub fn deterministic_tiebreak(&self) -> [u8; 32] {
        sha256(&[b"DRGWADV1/tiebreak", &self.payload.cluster_genesis, &self.payload.program_id, &self.payload.operator_pubkey, &self.ed448_pk, self.endpoint_url().as_bytes()])
    }

    pub fn endpoint_url(&self) -> &str { &self.payload.endpoint_url }
}

/// JSON representation returned by `GET /v1/worker/advert` (all binary fields hex).
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct SignedWorkerAdvertJson {
    pub format: String,
    pub cluster_genesis_hex: String,
    pub program_id: String,
    pub operator_pubkey: String,
    pub endpoint_url: String,
    pub model_id: u64,
    pub manifest_root_hex: String,
    pub hosted_layers: HostedLayers,
    pub col_shard_assignment: Option<(u16, u16)>,
    pub min_unit_price: u64,
    pub max_packed_rows: u32,
    pub load_permille: u16,
    pub announced_slot: u64,
    pub ed448_pk_hex: String,
    pub mldsa44_pk_hex: String,
    pub ed448_signature_hex: String,
    pub mldsa44_signature_hex: String,
}

impl From<&SignedWorkerAdvert> for SignedWorkerAdvertJson {
    fn from(a: &SignedWorkerAdvert) -> Self {
        Self {
            format: "DRGWADV1".into(),
            cluster_genesis_hex: hex_encode(&a.payload.cluster_genesis),
            program_id: Address::new_from_array(a.payload.program_id).to_string(),
            operator_pubkey: Address::new_from_array(a.payload.operator_pubkey).to_string(),
            endpoint_url: a.payload.endpoint_url.clone(),
            model_id: a.payload.model_id,
            manifest_root_hex: hex_encode(&a.payload.manifest_root),
            hosted_layers: a.payload.hosted_layers,
            col_shard_assignment: a.payload.col_shard_assignment,
            min_unit_price: a.payload.min_unit_price,
            max_packed_rows: a.payload.max_packed_rows,
            load_permille: a.payload.load_permille,
            announced_slot: a.payload.announced_slot,
            ed448_pk_hex: hex_encode(&a.ed448_pk),
            mldsa44_pk_hex: hex_vec(&a.mldsa44_pk),
            ed448_signature_hex: hex_encode(&a.ed448_signature),
            mldsa44_signature_hex: hex_vec(&a.mldsa44_signature),
        }
    }
}

impl TryFrom<SignedWorkerAdvertJson> for SignedWorkerAdvert {
    type Error = DiscoveryError;
    fn try_from(j: SignedWorkerAdvertJson) -> Result<Self, Self::Error> {
        if j.format != "DRGWADV1" { return Err(DiscoveryError::Malformed("format is not DRGWADV1")); }
        let program_id: Address = j.program_id.parse().map_err(|_| DiscoveryError::Malformed("program_id"))?;
        let operator_pubkey: Address = j.operator_pubkey.parse().map_err(|_| DiscoveryError::Malformed("operator_pubkey"))?;
        let mlpk = decode_hex_vec(&j.mldsa44_pk_hex)?;
        let mlsig = decode_hex_vec(&j.mldsa44_signature_hex)?;
        let out = Self {
            payload: WorkerAdvertPayload {
                cluster_genesis: hex_decode_fixed::<32>(&j.cluster_genesis_hex).map_err(|_| DiscoveryError::Malformed("cluster_genesis"))?,
                program_id: program_id.to_bytes(),
                operator_pubkey: operator_pubkey.to_bytes(),
                endpoint_url: j.endpoint_url,
                model_id: j.model_id,
                manifest_root: hex_decode_fixed::<32>(&j.manifest_root_hex).map_err(|_| DiscoveryError::Malformed("manifest_root"))?,
                hosted_layers: j.hosted_layers,
                col_shard_assignment: j.col_shard_assignment,
                min_unit_price: j.min_unit_price,
                max_packed_rows: j.max_packed_rows,
                load_permille: j.load_permille,
                announced_slot: j.announced_slot,
            },
            ed448_pk: hex_decode_fixed::<PUBLIC_KEY_LEN>(&j.ed448_pk_hex).map_err(|_| DiscoveryError::Malformed("ed448_pk"))?,
            mldsa44_pk: <[u8; MLDSA44_PK_LEN]>::try_from(mlpk.as_slice()).map_err(|_| DiscoveryError::Malformed("mldsa44_pk length"))?,
            ed448_signature: hex_decode_fixed::<SIGNATURE_LEN>(&j.ed448_signature_hex).map_err(|_| DiscoveryError::Malformed("ed448_signature"))?,
            mldsa44_signature: <[u8; MLDSA44_SIG_LEN]>::try_from(mlsig.as_slice()).map_err(|_| DiscoveryError::Malformed("mldsa44_signature length"))?,
        };
        out.payload.validate()?;
        Ok(out)
    }
}

/// On-chain state an advert must match.
pub struct OperatorChainState {
    pub identity: OperatorNodeIdentity,
    pub bond: OperatorBond,
    pub model: ModelRecord,
}

/// Read the `(OperatorNodeIdentity, OperatorBond, ModelRecord)` triple for one advertised operator.
pub fn fetch_operator_chain_state(
    chain: &dyn ChainClient,
    program_id: &Address,
    operator: &Address,
    model_id: u64,
) -> Result<OperatorChainState, ChainError> {
    let (node_pda, _) = node_id_pda(program_id, operator);
    let data = chain.get_account_data(&node_pda)?
        .ok_or_else(|| ChainError::AccountNotFound(node_pda.to_string()))?;
    let identity = OperatorNodeIdentity::unpack(&data)
        .ok_or_else(|| ChainError::Decode("failed to unpack OperatorNodeIdentity".into()))?;
    Ok(OperatorChainState {
        identity,
        bond: chain.fetch_operator_bond(program_id, operator)?,
        model: chain.fetch_model(program_id, model_id)?,
    })
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DiscoveryError {
    Malformed(&'static str),
    InvalidSignature,
    InvalidPqSignature,
    ClusterMismatch,
    ProgramMismatch,
    ModelMismatch,
    ManifestMismatch,
    OperatorMismatch,
    Ed448KeyMismatch,
    PqKeyMismatch,
    IdentityUnverified,
    InsufficientBond,
    OperatorInactiveOrUnbonding,
    StaleSlot,
    FutureSlot,
    IncompleteShardRoster,
    ConflictingShardAssignment,
    SingleOperatorSybilRoster,
    NoHealthyWorker,
}

/// A verified worker candidate retained by the directory.
#[derive(Clone, Debug)]
pub struct VerifiedWorker {
    pub advert: SignedWorkerAdvert,
    pub operator: [u8; 32],
    pub effective_price: u64,
    pub load_permille: u16,
    pub tiebreak: [u8; 32],
}

/// Directory of verified worker adverts for exactly one `(cluster, program, model, manifest)`.
pub struct WorkerClusterDirectory {
    pub cluster_genesis: [u8; 32],
    pub program_id: [u8; 32],
    pub model_id: u64,
    pub manifest_root: [u8; 32],
    pub min_bond: u64,
    pub max_advert_age_slots: u64,
    workers: BTreeMap<String, VerifiedWorker>,
}

impl WorkerClusterDirectory {
    pub fn new(cluster_genesis: [u8; 32], program_id: [u8; 32], model_id: u64, manifest_root: [u8; 32], min_bond: u64) -> Self {
        Self { cluster_genesis, program_id, model_id, manifest_root, min_bond, max_advert_age_slots: DEFAULT_MAX_ADVERT_AGE_SLOTS, workers: BTreeMap::new() }
    }

    pub fn verify_advert(&self, advert: &SignedWorkerAdvert, chain: &OperatorChainState, current_slot: u64) -> Result<VerifiedWorker, DiscoveryError> {
        advert.verify_signatures()?;
        let p = &advert.payload;
        if p.cluster_genesis != self.cluster_genesis { return Err(DiscoveryError::ClusterMismatch); }
        if p.program_id != self.program_id { return Err(DiscoveryError::ProgramMismatch); }
        if p.model_id != self.model_id { return Err(DiscoveryError::ModelMismatch); }
        if p.manifest_root != self.manifest_root { return Err(DiscoveryError::ManifestMismatch); }
        if chain.model.model_id != self.model_id || chain.model.ptq1_merkle_root != self.manifest_root { return Err(DiscoveryError::ModelMismatch); }
        if chain.identity.operator != p.operator_pubkey || chain.bond.operator != p.operator_pubkey { return Err(DiscoveryError::OperatorMismatch); }
        if chain.identity.ed448_pk != advert.ed448_pk { return Err(DiscoveryError::Ed448KeyMismatch); }
        let pinned = chain.identity.mldsa44_pk_hash;
        if pinned == [0u8; 32] || pinned != advert.mldsa44_pk_hash() { return Err(DiscoveryError::PqKeyMismatch); }
        if chain.identity.verified != 1 { return Err(DiscoveryError::IdentityUnverified); }
        if chain.bond.active == 0 || chain.bond.unbonding_amount != 0 { return Err(DiscoveryError::OperatorInactiveOrUnbonding); }
        if chain.bond.bonded_amount < self.min_bond { return Err(DiscoveryError::InsufficientBond); }
        if p.announced_slot > current_slot {
            if p.announced_slot - current_slot > MAX_ADVERT_FUTURE_SLOTS { return Err(DiscoveryError::FutureSlot); }
        } else if current_slot - p.announced_slot > self.max_advert_age_slots {
            return Err(DiscoveryError::StaleSlot);
        }
        Ok(VerifiedWorker {
            effective_price: p.min_unit_price,
            load_permille: p.load_permille,
            tiebreak: advert.deterministic_tiebreak(),
            operator: p.operator_pubkey,
            advert: advert.clone(),
        })
    }

    /// Verify and insert/replace one advert keyed by endpoint. A fresher advert for the same
    /// endpoint replaces an older one; a regressing slot is stale input and refused.
    pub fn ingest_verified(&mut self, advert: &SignedWorkerAdvert, chain: &OperatorChainState, current_slot: u64) -> Result<(), DiscoveryError> {
        let verified = self.verify_advert(advert, chain, current_slot)?;
        if let Some(old) = self.workers.get(advert.endpoint_url()) {
            if advert.payload.announced_slot <= old.advert.payload.announced_slot { return Err(DiscoveryError::StaleSlot); }
        }
        self.workers.insert(advert.endpoint_url().to_string(), verified);
        Ok(())
    }

    /// Fetch chain state and ingest one advert in one call.
    pub fn ingest_from_chain(&mut self, chain: &dyn ChainClient, advert: &SignedWorkerAdvert, current_slot: u64) -> Result<(), DiscoveryError> {
        let program = Address::new_from_array(self.program_id);
        let operator = Address::new_from_array(advert.payload.operator_pubkey);
        let state = fetch_operator_chain_state(chain, &program, &operator, self.model_id)
            .map_err(|_| DiscoveryError::Malformed("chain state unavailable"))?;
        self.ingest_verified(advert, &state, current_slot)
    }

    pub fn ranked_workers(&self) -> Vec<&VerifiedWorker> {
        let mut out: Vec<_> = self.workers.values().collect();
        out.sort_by_key(|w| (w.effective_price, w.load_permille, w.tiebreak));
        out
    }

    /// Deterministic weighted/jittered primary selection. The weight falls with price and load and
    /// the draw is keyed by caller/nonce rather than vector position, so every client does not hot-spot
    /// whichever endpoint happened to be `workers[0]`.
    pub fn select_primary(&self, client_seed: &[u8; 32], nonce: u64) -> Result<&VerifiedWorker, DiscoveryError> {
        let workers = self.ranked_workers();
        if workers.is_empty() { return Err(DiscoveryError::NoHealthyWorker); }
        let mut weights = Vec::with_capacity(workers.len());
        let mut total = 0u128;
        for w in &workers {
            let price_score = 4096u128 / (1u128 + (w.effective_price as u128).min(4096));
            let load_score = 1001u128 - w.load_permille as u128;
            let weight = (price_score * load_score).max(1);
            total = total.saturating_add(weight);
            weights.push(weight);
        }
        let mut draw_bytes = [0u8; 32];
        let mut key = Vec::with_capacity(32 + 8 + 32);
        key.extend_from_slice(b"DRGWADV1/select");
        key.extend_from_slice(client_seed);
        key.extend_from_slice(&nonce.to_le_bytes());
        key.extend_from_slice(&self.manifest_root);
        draw_bytes.copy_from_slice(&blake3::hash(&key).as_bytes()[..]);
        let mut draw = (u128::from_le_bytes(draw_bytes[..16].try_into().expect("16")) % total) as u128;
        for (w, weight) in workers.iter().zip(weights) {
            if draw < weight { return Ok(*w); }
            draw -= weight;
        }
        workers.last().copied().ok_or(DiscoveryError::NoHealthyWorker)
    }

    /// Assemble a complete `0..shard_count` column-shard roster. Every shard must be present exactly
    /// once and every shard must be operated by a distinct bonded operator; otherwise the same operator
    /// could reconstruct/censor the whole erasure-coded row.
    pub fn assemble_col_shard_roster(&self, shard_count: u16) -> Result<Vec<&VerifiedWorker>, DiscoveryError> {
        if shard_count == 0 { return Err(DiscoveryError::IncompleteShardRoster); }
        let mut by_shard: Vec<Option<&VerifiedWorker>> = vec![None; shard_count as usize];
        let mut operators = BTreeSet::new();
        for w in self.workers.values() {
            let Some((shard, count)) = w.advert.payload.col_shard_assignment else { continue };
            if count != shard_count { continue; }
            if shard >= count { return Err(DiscoveryError::ConflictingShardAssignment); }
            let slot = &mut by_shard[shard as usize];
            if slot.is_some() { return Err(DiscoveryError::ConflictingShardAssignment); }
            if !operators.insert(w.operator) { return Err(DiscoveryError::SingleOperatorSybilRoster); }
            *slot = Some(w);
        }
        if operators.len() != shard_count as usize || by_shard.iter().any(Option::is_none) {
            return Err(DiscoveryError::IncompleteShardRoster);
        }
        Ok(by_shard.into_iter().map(Option::unwrap).collect())
    }

    pub fn len(&self) -> usize { self.workers.len() }
    pub fn is_empty(&self) -> bool { self.workers.is_empty() }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn keys(seed: u8) -> (Ed448SigningKey, ReceiptPqKey) {
        let ed = Ed448SigningKey::from_seed([seed; 57]);
        let pq = ReceiptPqKey::from_ed448(&ed);
        (ed, pq)
    }

    fn payload(_ed: &Ed448SigningKey, seed: u8, shard: Option<(u16, u16)>, price: u64, load: u16, slot: u64) -> WorkerAdvertPayload {
        WorkerAdvertPayload {
            cluster_genesis: [7; 32], program_id: [9; 32], operator_pubkey: [seed; 32],
            endpoint_url: format!("http://worker-{seed}.test:8000"), model_id: 77,
            manifest_root: [3; 32], hosted_layers: HostedLayers::full_range(2),
            col_shard_assignment: shard, min_unit_price: price, max_packed_rows: 8,
            load_permille: load, announced_slot: slot,
        }
    }

    fn chain_state(operator: [u8; 32], ed: &Ed448SigningKey, pq: &ReceiptPqKey, active: u8, unbonding: u64, bond: u64) -> OperatorChainState {
        OperatorChainState {
            identity: OperatorNodeIdentity { operator, operator_id: [1; 32], ed448_pk: ed.verifying_key().0, x448_pk: [2; 56], pq_root: [3; 32], verified: 1, bump: 0, mldsa44_pk_hash: pq.pk_hash(), prev_operator_id: [0; 32], prev_ed448_pk: [0; 57], prev_pq_root: [0; 32], prev_mldsa44_pk_hash: [0; 32], rotated_at_slot: 0, prev_valid_until_slot: 0, generation: 0 },
            bond: OperatorBond { operator, vault: [4; 32], bonded_amount: bond, unbonding_amount: unbonding, unbond_requested_slot: 0, unbond_ready_slot: 0, withdraw_locked_until_slot: 0, epochs_clean: 0, reputation_weight: 0, slashed_count: 0, active_challenges: 0, active_disputes: 0, total_slashed: 0, auto_compound: 0, active, bump: 0, vault_bump: 0, last_clean_epoch: 0 },
            model: ModelRecord { model_id: 77, registrar: [5; 32], ptq1_merkle_root: [3; 32], dim_m: 1, dim_k: 128, dim_n: 128, dim_r: 128, num_layers: 2, block_admissible_flag: 1, creator_royalty_pubkey: [0; 32], royalty_bps: 0, bump: 0, w_mat_root: [6; 32], h_mat_root: [7; 32], case_a_len: 0, scale_mode: 0, scale_shift_s: 0 },
        }
    }

    fn directory() -> WorkerClusterDirectory { WorkerClusterDirectory::new([7; 32], [9; 32], 77, [3; 32], 100) }

    fn advert(seed: u8, shard: Option<(u16, u16)>, price: u64, load: u16, slot: u64) -> (SignedWorkerAdvert, OperatorChainState) {
        let (ed, pq) = keys(seed);
        let p = payload(&ed, seed, shard, price, load, slot);
        let a = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
        let st = chain_state([seed; 32], &ed, &pq, 1, 0, 1_000);
        (a, st)
    }

    #[test]
    fn valid_advert_verifies_and_directory_accepts_it() {
        let (a, st) = advert(1, None, 10, 100, 500);
        a.verify_signatures().unwrap();
        let mut d = directory();
        d.ingest_verified(&a, &st, 510).unwrap();
        assert_eq!(d.len(), 1);
        let json = SignedWorkerAdvertJson::from(&a);
        let back = SignedWorkerAdvert::try_from(serde_json::from_value(serde_json::to_value(json).unwrap()).unwrap()).unwrap();
        assert_eq!(back, a);
    }

    #[test]
    fn forged_unbonded_and_stale_adverts_are_rejected() {
        let (mut a, st) = advert(2, None, 10, 100, 500);
        let d = directory();
        a.ed448_signature[0] ^= 1;
        assert_eq!(d.verify_advert(&a, &st, 500).unwrap_err(), DiscoveryError::InvalidSignature);
        let (a, mut st) = advert(2, None, 10, 100, 500);
        st.bond.unbonding_amount = 1;
        assert_eq!(d.verify_advert(&a, &st, 500).unwrap_err(), DiscoveryError::OperatorInactiveOrUnbonding);
        st.bond.unbonding_amount = 0;
        st.bond.bonded_amount = 99;
        assert_eq!(d.verify_advert(&a, &st, 500).unwrap_err(), DiscoveryError::InsufficientBond);
        st.bond.bonded_amount = 1_000;
        assert_eq!(d.verify_advert(&a, &st, 500 + DEFAULT_MAX_ADVERT_AGE_SLOTS + 1).unwrap_err(), DiscoveryError::StaleSlot);
        assert_eq!(d.verify_advert(&a, &st, 480).unwrap_err(), DiscoveryError::FutureSlot);
    }

    #[test]
    fn weighted_primary_rotation_does_not_hot_spot_first_worker() {
        let mut d = directory();
        for seed in [10u8, 11, 12] {
            let (a, st) = advert(seed, None, 10, 100, 500);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        let seed = [42u8; 32];
        let selected: BTreeSet<_> = (0..80u64).map(|i| d.select_primary(&seed, i).unwrap().operator).collect();
        assert_eq!(selected.len(), 3, "deterministic weighted rotation must reach every healthy worker");
    }

    #[test]
    fn complete_column_shard_roster_requires_distinct_operators() {
        let mut d = directory();
        for seed in [20u8, 21, 22] {
            let (a, st) = advert(seed, Some(((seed - 20) as u16, 3)), 10, 100, 500);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        let roster = d.assemble_col_shard_roster(3).unwrap();
        assert_eq!(roster.len(), 3);
        assert_eq!(roster[0].advert.payload.col_shard_assignment, Some((0, 3)));
        assert!(d.assemble_col_shard_roster(4).is_err());
    }

    #[test]
    fn single_operator_multi_shard_roster_is_refused_as_sybil() {
        let (ed, pq) = keys(30);
        let st = chain_state([30; 32], &ed, &pq, 1, 0, 1_000);
        let mut d = directory();
        for shard in 0..2u16 {
            let mut p = payload(&ed, 30, Some((shard, 2)), 10, 100, 500);
            p.endpoint_url = format!("http://sybil-{shard}.test");
            let a = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        assert_eq!(d.assemble_col_shard_roster(2).unwrap_err(), DiscoveryError::SingleOperatorSybilRoster);
    }
}
