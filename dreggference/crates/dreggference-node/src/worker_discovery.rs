// SPDX-License-Identifier: AGPL-3.0-or-later
//! Post-quantum worker discovery, load-balanced primary selection, and column-shard roster assembly.
//!
//! Workers serve a live `DRGWADV1` [`SignedWorkerAdvert`] over `GET /v1/worker/advert`. The advert is
//! signed conjunctively by the worker's strict Ed448 node identity and its operator-pinned ML-DSA-44
//! key, and binds the cluster, program, model, manifest, endpoint, layer range/bitmap, optional
//! column-shard assignment, price, capacity, load, and chain slot. A [`WorkerClusterDirectory`] accepts
//! an advert only when that signed evidence matches the operator's on-chain `OperatorNodeIdentity`,
//! `OperatorBond`, and `ModelRecord`.

pub mod full_pass;

use std::collections::{BTreeMap, BTreeSet};

use dregg_id::ed448::{Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, PUBLIC_KEY_LEN, SIGNATURE_LEN};
use dreggference_sdk::ed448_slash::node_id_pda;
use dreggference_wire::ed448_slash::{OperatorNodeIdentity, NODE_ID_DISC};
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

/// An operator the program's registry admits right now: a verified `OperatorNodeIdentity` with
/// an `ML-DSA-44` receipt key on record, and an active bond that is not unbonding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RegisteredOperator {
    /// Solana key that owns the bond and the identity.
    pub operator: [u8; 32],
    pub operator_id: [u8; 32],
    /// `SHA-256` of the operator's `ML-DSA-44` receipt key: the key hash a
    /// `provider_market::WorkerPin` names.
    pub mldsa44_pk_hash: [u8; 32],
    pub bonded_amount: u64,
}

/// The roster the chain itself supplies: every identity account of `program_id` that passes the
/// admission rules of [`WorkerClusterDirectory::verify_advert`] (verified identity, receipt key on
/// record, bond active, not unbonding, at least `min_bond`), in operator-key order.
///
/// An identity whose bond account is missing or does not unpack is left out. Any other read
/// failure fails the whole call, so a partial RPC answer never passes for the full roster. The
/// result is as trustworthy as `chain`: a caller on a public cluster pins the cluster's genesis
/// first and reads at the commitment `chain` uses.
pub fn registered_operators(
    chain: &dyn ChainClient,
    program_id: &Address,
    min_bond: u64,
) -> Result<Vec<RegisteredOperator>, ChainError> {
    let mut roster = BTreeMap::new();
    for account in chain.get_program_accounts(program_id, &NODE_ID_DISC)? {
        let Some(identity) = OperatorNodeIdentity::unpack(&account.data) else { continue };
        let operator = Address::new_from_array(identity.operator);
        // The identity lives at its operator's PDA; an account elsewhere with the same bytes is
        // not the registry's record of that operator.
        if account.address != node_id_pda(program_id, &operator).0
            || identity.verified != 1
            || identity.mldsa44_pk_hash == [0u8; 32]
        {
            continue;
        }
        let bond = match chain.fetch_operator_bond(program_id, &operator) {
            Ok(bond) => bond,
            Err(ChainError::AccountNotFound(_) | ChainError::Decode(_)) => continue,
            Err(e) => return Err(e),
        };
        if bond.operator != identity.operator
            || bond.active == 0
            || bond.unbonding_amount != 0
            || bond.bonded_amount < min_bond
        {
            continue;
        }
        roster.insert(
            identity.operator,
            RegisteredOperator {
                operator: identity.operator,
                operator_id: identity.operator_id,
                mldsa44_pk_hash: identity.mldsa44_pk_hash,
                bonded_amount: bond.bonded_amount,
            },
        );
    }
    Ok(roster.into_values().collect())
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
    SingleOperatorSybilRoster,
    NoHealthyWorker,
    /// The advert claims a layer at or past the registered model's `num_layers`.
    LayersOutOfModel,
    /// The worker's advert does not claim a layer the caller is about to stage on it.
    LayersNotHosted,
    /// The operator already holds [`MAX_ENDPOINTS_PER_OPERATOR`] endpoints in this directory.
    OperatorEndpointCap,
}

/// Most endpoints one operator may hold in a directory; a further endpoint is refused rather than
/// letting one bond fill the client's memory.
pub const MAX_ENDPOINTS_PER_OPERATOR: usize = 64;

/// Canonical form of an advert endpoint: scheme and authority lowercased, the scheme's default port
/// dropped, trailing `/` removed. Two spellings of one endpoint share a directory key.
pub fn normalize_endpoint(url: &str) -> Result<String, DiscoveryError> {
    let url = url.trim();
    let (scheme, rest) = url.split_once("://").ok_or(DiscoveryError::Malformed("endpoint has no scheme"))?;
    let scheme = scheme.to_ascii_lowercase();
    let default_port = match scheme.as_str() {
        "http" => ":80",
        "https" => ":443",
        _ => return Err(DiscoveryError::Malformed("endpoint scheme is not http or https")),
    };
    let (authority, path) = match rest.find('/') {
        Some(i) => (&rest[..i], &rest[i..]),
        None => (rest, ""),
    };
    if authority.is_empty() || authority.contains('@') {
        return Err(DiscoveryError::Malformed("endpoint authority is empty or carries userinfo"));
    }
    let mut authority = authority.to_ascii_lowercase();
    if authority.ends_with(default_port) {
        authority.truncate(authority.len() - default_port.len());
    }
    Ok(format!("{scheme}://{authority}{}", path.trim_end_matches('/')))
}

impl HostedLayers {
    /// One past the highest layer this set names.
    pub fn end_exclusive(&self) -> u32 {
        match *self {
            Self::Range { first, count } => first as u32 + count as u32,
            Self::Bitmap { base, bits } => base as u32 + (128 - bits.leading_zeros()),
        }
    }

    /// Whether every layer in `first..first + count` is in this set.
    pub fn contains_all(&self, first: u16, count: u16) -> bool {
        count > 0 && (first as u32 + count as u32) <= u16::MAX as u32 + 1
            && (first as u32..first as u32 + count as u32).all(|l| self.contains(l as u16))
    }
}

/// A verified worker candidate retained by the directory.
#[derive(Clone, Debug)]
pub struct VerifiedWorker {
    pub advert: SignedWorkerAdvert,
    pub operator: [u8; 32],
    /// [`normalize_endpoint`] of the advert's URL; with `operator`, the directory key.
    pub endpoint: String,
    /// `OperatorBond.bonded_amount` at the last chain check; the selection weight.
    pub bonded_amount: u64,
    pub effective_price: u64,
    pub load_permille: u16,
    pub tiebreak: [u8; 32],
}

impl VerifiedWorker {
    /// Check, before staging layers `first..first + count` on this worker, that its signed advert
    /// claims them. A worker that then cannot serve a layer it claimed should be
    /// [`WorkerClusterDirectory::evict_operator`]ed.
    pub fn require_layers(&self, first: u16, count: u16) -> Result<(), DiscoveryError> {
        if self.advert.payload.hosted_layers.contains_all(first, count) {
            Ok(())
        } else {
            Err(DiscoveryError::LayersNotHosted)
        }
    }
}

/// Directory of verified worker adverts for exactly one `(cluster, program, model, manifest)`.
///
/// Entries are keyed by `(operator, normalized endpoint)`, so an advert can replace only an entry
/// its own operator signed. Primary selection draws an *operator* in proportion to its bond, then
/// that operator's cheapest, least-loaded endpoint: extra endpoints and zero advertised price or
/// load buy no extra share of traffic. Bond and identity are re-read from chain by
/// [`Self::revalidate_from_chain`] and [`Self::select_primary_live`], not only at ingest.
pub struct WorkerClusterDirectory {
    pub cluster_genesis: [u8; 32],
    pub program_id: [u8; 32],
    pub model_id: u64,
    pub manifest_root: [u8; 32],
    pub min_bond: u64,
    pub max_advert_age_slots: u64,
    workers: BTreeMap<([u8; 32], String), VerifiedWorker>,
}

impl WorkerClusterDirectory {
    pub fn new(cluster_genesis: [u8; 32], program_id: [u8; 32], model_id: u64, manifest_root: [u8; 32], min_bond: u64) -> Self {
        Self { cluster_genesis, program_id, model_id, manifest_root, min_bond, max_advert_age_slots: DEFAULT_MAX_ADVERT_AGE_SLOTS, workers: BTreeMap::new() }
    }

    pub fn verify_advert(&self, advert: &SignedWorkerAdvert, chain: &OperatorChainState, current_slot: u64) -> Result<VerifiedWorker, DiscoveryError> {
        advert.verify_signatures()?;
        let p = &advert.payload;
        let endpoint = normalize_endpoint(&p.endpoint_url)?;
        if p.cluster_genesis != self.cluster_genesis { return Err(DiscoveryError::ClusterMismatch); }
        if p.program_id != self.program_id { return Err(DiscoveryError::ProgramMismatch); }
        if p.model_id != self.model_id { return Err(DiscoveryError::ModelMismatch); }
        if p.manifest_root != self.manifest_root { return Err(DiscoveryError::ManifestMismatch); }
        if chain.model.model_id != self.model_id || chain.model.ptq1_merkle_root != self.manifest_root { return Err(DiscoveryError::ModelMismatch); }
        // Layer claims are self-declared; bound them by the registered model so a worker cannot
        // claim layers that do not exist. Whether it holds them is checked when it is staged.
        if p.hosted_layers.end_exclusive() > chain.model.num_layers { return Err(DiscoveryError::LayersOutOfModel); }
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
            endpoint,
            bonded_amount: chain.bond.bonded_amount,
            advert: advert.clone(),
        })
    }

    /// Verify and insert/replace one advert keyed by `(operator, normalized endpoint)`. Only a
    /// strictly fresher advert from the same operator replaces an entry; another operator naming
    /// the same URL gets its own entry and cannot evict this one.
    pub fn ingest_verified(&mut self, advert: &SignedWorkerAdvert, chain: &OperatorChainState, current_slot: u64) -> Result<(), DiscoveryError> {
        let verified = self.verify_advert(advert, chain, current_slot)?;
        let key = (verified.operator, verified.endpoint.clone());
        match self.workers.get(&key) {
            Some(old) => {
                if advert.payload.announced_slot <= old.advert.payload.announced_slot { return Err(DiscoveryError::StaleSlot); }
            }
            None => {
                let held = self.workers.keys().filter(|(op, _)| *op == verified.operator).count();
                if held >= MAX_ENDPOINTS_PER_OPERATOR { return Err(DiscoveryError::OperatorEndpointCap); }
            }
        }
        // The bond just read is the operator's current weight on every endpoint it holds.
        for w in self.workers.values_mut().filter(|w| w.operator == verified.operator) {
            w.bonded_amount = verified.bonded_amount;
        }
        self.workers.insert(key, verified);
        Ok(())
    }

    /// Fetch chain state and ingest one advert in one call.
    pub fn ingest_from_chain(&mut self, chain: &dyn ChainClient, advert: &SignedWorkerAdvert, current_slot: u64) -> Result<(), DiscoveryError> {
        let state = self.fetch_state(chain, &advert.payload.operator_pubkey)?;
        self.ingest_verified(advert, &state, current_slot)
    }

    fn fetch_state(&self, chain: &dyn ChainClient, operator: &[u8; 32]) -> Result<OperatorChainState, DiscoveryError> {
        let program = Address::new_from_array(self.program_id);
        let operator = Address::new_from_array(*operator);
        fetch_operator_chain_state(chain, &program, &operator, self.model_id)
            .map_err(|_| DiscoveryError::Malformed("chain state unavailable"))
    }

    /// Re-check every advert of `operator` against fresh chain state. On any failure (unbonding,
    /// inactive, bond below the floor, rotated key, stale advert) all of the operator's entries
    /// are removed and the error is returned.
    pub fn revalidate_operator(&mut self, operator: &[u8; 32], chain: &OperatorChainState, current_slot: u64) -> Result<(), DiscoveryError> {
        let keys: Vec<_> = self.workers.keys().filter(|(op, _)| op == operator).cloned().collect();
        let mut refreshed = Vec::with_capacity(keys.len());
        for key in &keys {
            match self.verify_advert(&self.workers[key].advert, chain, current_slot) {
                Ok(v) => refreshed.push((key.clone(), v)),
                Err(e) => {
                    self.evict_operator(operator);
                    return Err(e);
                }
            }
        }
        self.workers.extend(refreshed);
        Ok(())
    }

    /// Re-read every listed operator's chain state and drop those that fail. A chain read that
    /// fails also drops the operator: the directory never serves an operator it could not check.
    /// Returns the number of operators removed.
    pub fn revalidate_from_chain(&mut self, chain: &dyn ChainClient, current_slot: u64) -> usize {
        let operators: BTreeSet<[u8; 32]> = self.workers.keys().map(|(op, _)| *op).collect();
        let mut removed = 0;
        for op in operators {
            let ok = match self.fetch_state(chain, &op) {
                Ok(state) => self.revalidate_operator(&op, &state, current_slot).is_ok(),
                Err(_) => {
                    self.evict_operator(&op);
                    false
                }
            };
            if !ok { removed += 1; }
        }
        removed
    }

    /// Remove every entry of `operator`: it failed a chain check, a receipt, or to serve a layer
    /// or shard it advertised.
    pub fn evict_operator(&mut self, operator: &[u8; 32]) {
        self.workers.retain(|(op, _), _| op != operator);
    }

    /// Drop adverts older than `max_advert_age_slots` at `current_slot`.
    pub fn prune_stale(&mut self, current_slot: u64) {
        let max_age = self.max_advert_age_slots;
        self.workers.retain(|_, w| current_slot.saturating_sub(w.advert.payload.announced_slot) <= max_age);
    }

    pub fn ranked_workers(&self) -> Vec<&VerifiedWorker> {
        let mut out: Vec<_> = self.workers.values().collect();
        out.sort_by_key(|w| (w.effective_price, w.load_permille, w.tiebreak));
        out
    }

    /// Deterministic bond-weighted primary selection keyed by the caller's seed and nonce.
    pub fn select_primary(&self, client_seed: &[u8; 32], nonce: u64) -> Result<&VerifiedWorker, DiscoveryError> {
        self.select_primary_hosting(client_seed, nonce, None)
    }

    /// As [`Self::select_primary`], restricted to endpoints whose advert claims every layer in
    /// `layers = Some((first, count))`.
    ///
    /// Step 1 draws one operator with probability proportional to its bond; each operator counts
    /// once however many endpoints it lists. Step 2 takes that operator's best eligible endpoint by
    /// `(price, load, tiebreak)`. Advertised price and load therefore order an operator's own
    /// endpoints and never its share against other operators.
    pub fn select_primary_hosting(&self, client_seed: &[u8; 32], nonce: u64, layers: Option<(u16, u16)>) -> Result<&VerifiedWorker, DiscoveryError> {
        let mut best: BTreeMap<[u8; 32], &VerifiedWorker> = BTreeMap::new();
        for w in self.workers.values() {
            if let Some((first, count)) = layers {
                if w.require_layers(first, count).is_err() { continue; }
            }
            let slot = best.entry(w.operator).or_insert(w);
            if (w.effective_price, w.load_permille, w.tiebreak) < (slot.effective_price, slot.load_permille, slot.tiebreak) {
                *slot = w;
            }
        }
        if best.is_empty() { return Err(DiscoveryError::NoHealthyWorker); }
        let total: u128 = best.values().map(|w| (w.bonded_amount as u128).max(1)).sum();
        let mut key = Vec::with_capacity(15 + 32 + 8 + 32);
        key.extend_from_slice(b"DRGWADV1/select");
        key.extend_from_slice(client_seed);
        key.extend_from_slice(&nonce.to_le_bytes());
        key.extend_from_slice(&self.manifest_root);
        let h = blake3::hash(&key);
        let mut draw = u128::from_le_bytes(h.as_bytes()[..16].try_into().expect("16 bytes")) % total;
        for w in best.values() {
            let weight = (w.bonded_amount as u128).max(1);
            if draw < weight { return Ok(*w); }
            draw -= weight;
        }
        unreachable!("draw < total = sum of weights")
    }

    /// Select a primary and re-check its operator against chain state read now. An operator that
    /// fails is evicted and the draw repeats over the rest, so a bond that started unbonding after
    /// ingest is never selected.
    pub fn select_primary_live(
        &mut self,
        chain: &dyn ChainClient,
        client_seed: &[u8; 32],
        nonce: u64,
        layers: Option<(u16, u16)>,
        current_slot: u64,
    ) -> Result<VerifiedWorker, DiscoveryError> {
        loop {
            let pick = self.select_primary_hosting(client_seed, nonce, layers)?;
            let operator = pick.operator;
            let key = (operator, pick.endpoint.clone());
            match self.fetch_state(chain, &operator) {
                Ok(state) if self.revalidate_operator(&operator, &state, current_slot).is_ok() => {
                    return Ok(self.workers[&key].clone());
                }
                Ok(_) => {}
                Err(_) => self.evict_operator(&operator),
            }
        }
    }

    /// Assemble a complete `0..shard_count` column-shard roster with a distinct bonded operator per
    /// shard (one operator holding two shards could reconstruct or censor the coded row).
    ///
    /// A shard may have several claimants. The roster is a matching of shards to distinct
    /// operators, preferring higher bond, so a second operator claiming an already-held shard adds a
    /// candidate and cannot block assembly. Fails only when no such matching exists.
    pub fn assemble_col_shard_roster(&self, shard_count: u16) -> Result<Vec<&VerifiedWorker>, DiscoveryError> {
        self.assemble_col_shard_roster_excluding(shard_count, &BTreeSet::new())
    }

    /// As [`Self::assemble_col_shard_roster`], never using an operator in `excluded`: a client that
    /// caught a shard holder answering wrongly re-assembles without it.
    pub fn assemble_col_shard_roster_excluding(&self, shard_count: u16, excluded: &BTreeSet<[u8; 32]>) -> Result<Vec<&VerifiedWorker>, DiscoveryError> {
        if shard_count == 0 { return Err(DiscoveryError::IncompleteShardRoster); }
        let n = shard_count as usize;
        // Per shard, the best endpoint of each claiming operator, in preference order.
        let mut cands: Vec<BTreeMap<[u8; 32], &VerifiedWorker>> = vec![BTreeMap::new(); n];
        for w in self.workers.values() {
            let Some((shard, count)) = w.advert.payload.col_shard_assignment else { continue };
            if count != shard_count || shard >= count || excluded.contains(&w.operator) { continue; }
            let slot = cands[shard as usize].entry(w.operator).or_insert(w);
            if (w.effective_price, w.load_permille, w.tiebreak) < (slot.effective_price, slot.load_permille, slot.tiebreak) {
                *slot = w;
            }
        }
        if cands.iter().any(BTreeMap::is_empty) { return Err(DiscoveryError::IncompleteShardRoster); }
        let prefs: Vec<Vec<&VerifiedWorker>> = cands
            .into_iter()
            .map(|m| {
                let mut v: Vec<_> = m.into_values().collect();
                v.sort_by_key(|w| (std::cmp::Reverse(w.bonded_amount), w.effective_price, w.load_permille, w.tiebreak));
                v
            })
            .collect();
        // Kuhn's augmenting paths: shard -> operator, each operator matched at most once.
        fn augment<'a>(
            shard: usize,
            prefs: &[Vec<&'a VerifiedWorker>],
            owner: &mut BTreeMap<[u8; 32], usize>,
            seen: &mut BTreeSet<[u8; 32]>,
        ) -> bool {
            for w in &prefs[shard] {
                if !seen.insert(w.operator) { continue; }
                let free = match owner.get(&w.operator) {
                    None => true,
                    Some(&other) => augment(other, prefs, owner, seen),
                };
                if free {
                    owner.insert(w.operator, shard);
                    return true;
                }
            }
            false
        }
        let mut owner: BTreeMap<[u8; 32], usize> = BTreeMap::new();
        for shard in 0..n {
            if !augment(shard, &prefs, &mut owner, &mut BTreeSet::new()) {
                return Err(DiscoveryError::SingleOperatorSybilRoster);
            }
        }
        let mut roster: Vec<Option<&VerifiedWorker>> = vec![None; n];
        for (op, shard) in owner {
            roster[shard] = prefs[shard].iter().copied().find(|w| w.operator == op);
        }
        Ok(roster.into_iter().map(|w| w.expect("every shard matched")).collect())
    }

    pub fn len(&self) -> usize { self.workers.len() }
    pub fn is_empty(&self) -> bool { self.workers.is_empty() }
}

#[cfg(test)]
mod tests {
    use super::*;

    pub(super) fn keys(seed: u8) -> (Ed448SigningKey, ReceiptPqKey) {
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

    pub(super) fn directory() -> WorkerClusterDirectory { WorkerClusterDirectory::new([7; 32], [9; 32], 77, [3; 32], 100) }

    fn advert(seed: u8, shard: Option<(u16, u16)>, price: u64, load: u16, slot: u64) -> (SignedWorkerAdvert, OperatorChainState) {
        let (ed, pq) = keys(seed);
        let p = payload(&ed, seed, shard, price, load, slot);
        let a = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
        let st = chain_state([seed; 32], &ed, &pq, 1, 0, 1_000);
        (a, st)
    }

    mod full_pass {
        use super::super::full_pass::{AdmissionError, Bidder};
        use super::{advert_with, directory, keys, DiscoveryError, OperatorChainState};
        use dreggference_sdk::provider_market::{
            BuyerPolicy, Market, MarketError, Offer, Request, SignedOffer,
        };
        use dreggference_wire::pool5::pool5_scope;

        fn request() -> Request {
            Request {
                id: [1; 32],
                scope: pool5_scope(&[9; 32], &[7; 32], &[8; 32]),
                buyer: [90; 32],
                asset: [0; 32],
                model_plan: [4; 32],
                policy: [5; 32],
                deadline: 900,
            }
        }
        fn policy() -> BuyerPolicy {
            BuyerPolicy {
                ticks: 4,
                cap: 8,
                max_price: 2,
                incumbent: None,
                switch_cost: 0,
            }
        }
        fn ask(key: u8, payee: u8, request: Request) -> SignedOffer {
            let (_, signer) = keys(key);
            let offer = Offer {
                request,
                payee: [payee; 32],
                capacity: 2,
                unit_price: 2,
                ready_at: 501,
                slots_per_tick: 10,
            };
            let signed = offer
                .sign(crate::service_offer::fixture_standing(), *signer.pk(), |m, c| signer.sign_message(m, c))
                .unwrap();
            SignedOffer::from_bytes(&signed.to_bytes()).unwrap()
        }
        fn bidder<'a>(state: &'a OperatorChainState, endpoint: &'a str, payee: u8) -> Bidder<'a> {
            Bidder {
                operator: state.identity.operator,
                endpoint,
                payee: [payee; 32],
                state,
            }
        }
        #[test]
        fn award_uses_signed_pass_terms_and_preserves_buyer_order() {
            let mut d = directory();
            let (a, sa) = advert_with(1, "https://alpha.test", None, 80, 500, 500, 1000);
            let (b, sb) = advert_with(2, "https://beta.test", None, 20, 0, 500, 1000);
            d.ingest_verified(&a, &sa, 500).unwrap();
            d.ingest_verified(&b, &sb, 500).unwrap();
            let roster = [
                bidder(&sa, "https://ALPHA.test:443/", 11),
                bidder(&sb, "https://beta.test", 12),
            ];
            let tender = d
                .full_pass_tender(request(), [8; 32], &roster, 500)
                .unwrap();
            let r = tender.request();
            let mut market = Market::default();
            // No bid, an unbound ask, another key, another payee and another
            // execution plan each leave the tender available for a real award.
            for offers in [
                vec![],
                vec![ask(1, 11, request())],
                vec![ask(3, 11, r)],
                vec![ask(1, 12, r)],
                vec![ask(
                    1,
                    11,
                    Request {
                        model_plan: [99; 32],
                        ..r
                    },
                )],
            ] {
                assert_eq!(
                    tender
                        .award(&d, &roster, 501, &mut market, &policy(), &offers)
                        .unwrap_err(),
                    AdmissionError::Market(MarketError::NoEligibleOffer)
                );
            }
            let fresh = advert_with(1, "https://alpha.test", None, 10, 0, 503, 1000).0;
            d.ingest_verified(&fresh, &sa, 503).unwrap();
            let offers = [ask(2, 12, r), ask(1, 11, r)];
            let award = tender
                .award(&d, &roster, 504, &mut market, &policy(), &offers)
                .unwrap();
            assert_eq!(award.plan.reserved, 8);
            assert_eq!(award.routes.len(), 2);
            assert_eq!(award.routes[0].endpoint, "https://alpha.test");
            assert_eq!(award.routes[1].operator, [2; 32]);
            for (i, lease) in award.plan.leases.iter().enumerate() {
                assert_eq!(lease.payee, roster[i].payee);
                assert_eq!(lease.key_hash, roster[i].state.identity.mldsa44_pk_hash);
                assert_eq!(lease.ticks, 2);
            }
            assert_eq!(
                tender
                    .award(&d, &roster, 504, &mut market, &policy(), &offers)
                    .unwrap_err(),
                AdmissionError::Market(MarketError::AlreadyAwarded)
            );
        }

        #[test]
        fn rechecks_route_bond_identity_and_freshness_before_award() {
            let mut d = directory();
            let (a, mut state) = advert_with(1, "https://alpha.test", None, 5, 400, 500, 1000);
            let other = advert_with(1, "https://other.test", None, 5, 400, 500, 1000).0;
            d.ingest_verified(&a, &state, 500).unwrap();
            d.ingest_verified(&other, &state, 500).unwrap();
            let pin = bidder(&state, a.endpoint_url(), 11);
            let alternate = bidder(&state, other.endpoint_url(), 12);
            assert!(matches!(
                d.full_pass_tender(request(), [9; 32], &[pin], 500),
                Err(AdmissionError::WrongPool)
            ));
            assert!(matches!(
                d.full_pass_tender(request(), [8; 32], &[pin, alternate], 500),
                Err(AdmissionError::Market(MarketError::InvalidPins))
            ));
            let tender = d.full_pass_tender(request(), [8; 32], &[pin], 500).unwrap();
            let offers = [ask(1, 11, tender.request())];
            let mut market = Market::default();
            let mut reject = |candidate: Bidder<'_>, slot| {
                tender
                    .award(&d, &[candidate], slot, &mut market, &policy(), &offers)
                    .unwrap_err()
            };
            assert_eq!(reject(pin, 499), AdmissionError::SlotRegressed);
            assert_eq!(
                reject(bidder(&state, other.endpoint_url(), 11), 501),
                AdmissionError::RosterChanged
            );
            assert_eq!(
                reject(bidder(&state, a.endpoint_url(), 12), 501),
                AdmissionError::RosterChanged
            );
            assert_eq!(
                reject(pin, 700),
                AdmissionError::Discovery(DiscoveryError::StaleSlot)
            );
            state.identity.generation += 1;
            assert_eq!(
                reject(bidder(&state, a.endpoint_url(), 11), 501),
                AdmissionError::RosterChanged
            );
            state.bond.unbonding_amount = 1;
            assert_eq!(
                reject(bidder(&state, a.endpoint_url(), 11), 501),
                AdmissionError::Discovery(DiscoveryError::OperatorInactiveOrUnbonding)
            );
            assert_eq!(market.awarded_ids().count(), 0);
        }
    }

    #[test]
    fn valid_advert_verifies_and_directory_accepts_it() {
        let (a, st) = advert(1, None, 10, 100, 500);
        a.verify_signatures().unwrap();
        let mut d = directory();
        d.ingest_verified(&a, &st, 510).unwrap();
        assert_eq!(d.len(), 1);
        let json = SignedWorkerAdvertJson::from(&a);
        let back = SignedWorkerAdvert::try_from(
            serde_json::from_value::<SignedWorkerAdvertJson>(serde_json::to_value(json).unwrap()).unwrap(),
        )
        .unwrap();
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

    pub(super) fn advert_with(seed: u8, url: &str, shard: Option<(u16, u16)>, price: u64, load: u16, slot: u64, bond: u64) -> (SignedWorkerAdvert, OperatorChainState) {
        let (ed, pq) = keys(seed);
        let mut p = payload(&ed, seed, shard, price, load, slot);
        p.endpoint_url = url.to_string();
        let a = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
        (a, chain_state([seed; 32], &ed, &pq, 1, 0, bond))
    }

    /// Review 2026-12-08 sec. 4: the directory was keyed by URL, so any bonded stranger with a
    /// fresher slot replaced an honest operator's entry.
    #[test]
    fn stranger_naming_the_same_endpoint_cannot_evict_the_honest_advert() {
        let mut d = directory();
        let (honest, honest_st) = advert_with(40, "http://victim.test:8000", None, 10, 100, 500, 1_000);
        d.ingest_verified(&honest, &honest_st, 500).unwrap();
        for url in ["http://victim.test:8000", "HTTP://VICTIM.test:8000/", "http://victim.test:8000//"] {
            let (stranger, st) = advert_with(41, url, None, 0, 0, 505, 1_000);
            let _ = d.ingest_verified(&stranger, &st, 505);
        }
        let honest_entry = d.workers.get(&([40; 32], "http://victim.test:8000".to_string())).expect("honest entry survives");
        assert_eq!(honest_entry.advert, honest);
        assert_eq!(d.len(), 2, "the stranger gets its own (operator, endpoint) entry, once");
        // Spellings of one endpoint are one key for the same operator: a re-spelled stale advert is stale.
        let (respelled, st) = advert_with(40, "http://VICTIM.test:8000/", None, 10, 100, 500, 1_000);
        assert_eq!(d.ingest_verified(&respelled, &st, 500).unwrap_err(), DiscoveryError::StaleSlot);
        assert_eq!(normalize_endpoint("HTTPS://Host.Test:443/v1/").unwrap(), "https://host.test/v1");
        assert!(normalize_endpoint("ftp://host").is_err());
        assert!(normalize_endpoint("http://user@host").is_err());
    }

    /// Sec. 4: one extra claim on a held shard returned `ConflictingShardAssignment` and stopped
    /// roster assembly for everyone.
    #[test]
    fn shard_squatters_cannot_halt_roster_assembly() {
        let mut d = directory();
        for seed in [20u8, 21, 22] {
            let (a, st) = advert(seed, Some(((seed - 20) as u16, 3)), 10, 100, 500);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        // One squatter operator, more bond than anyone, claims every shard from three endpoints.
        for shard in 0..3u16 {
            let (a, st) = advert_with(23, &format!("http://squat-{shard}.test"), Some((shard, 3)), 0, 0, 500, 9_000);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        let roster = d.assemble_col_shard_roster(3).unwrap();
        let ops: BTreeSet<_> = roster.iter().map(|w| w.operator).collect();
        assert_eq!(ops.len(), 3, "distinct operator per shard");
        for (i, w) in roster.iter().enumerate() {
            assert_eq!(w.advert.payload.col_shard_assignment, Some((i as u16, 3)));
        }
        assert_eq!(roster.iter().filter(|w| w.operator == [23; 32]).count(), 1, "the squatter holds at most one shard");
        // Caught answering wrongly, the squatter is excluded and the honest roster assembles.
        let honest = d.assemble_col_shard_roster_excluding(3, &BTreeSet::from([[23u8; 32]])).unwrap();
        assert_eq!(honest.iter().map(|w| w.operator).collect::<Vec<_>>(), vec![[20; 32], [21; 32], [22; 32]]);
        // Without the honest shard-1 holder the only cover is reuse of one operator: refused.
        d.evict_operator(&[21; 32]);
        assert_eq!(d.assemble_col_shard_roster_excluding(3, &BTreeSet::from([[23u8; 32]])).unwrap_err(), DiscoveryError::IncompleteShardRoster);
    }

    /// Sec. 4: layer holdings were self-declared and never checked.
    #[test]
    fn layer_claims_are_bounded_by_the_model_and_checked_before_staging() {
        let d = directory(); // ModelRecord.num_layers = 2
        let (ed, pq) = keys(50);
        let mut p = payload(&ed, 50, None, 10, 100, 500);
        p.hosted_layers = HostedLayers::full_range(3);
        let a = SignedWorkerAdvert::sign(p.clone(), &ed, &pq).unwrap();
        let st = chain_state([50; 32], &ed, &pq, 1, 0, 1_000);
        assert_eq!(d.verify_advert(&a, &st, 500).unwrap_err(), DiscoveryError::LayersOutOfModel);
        p.hosted_layers = HostedLayers::Bitmap { base: 1, bits: 0b1 };
        let a = SignedWorkerAdvert::sign(p.clone(), &ed, &pq).unwrap();
        let w = d.verify_advert(&a, &st, 500).unwrap();
        assert!(w.require_layers(1, 1).is_ok());
        assert_eq!(w.require_layers(0, 2).unwrap_err(), DiscoveryError::LayersNotHosted);
        p.hosted_layers = HostedLayers::Bitmap { base: 1, bits: 0b10 };
        let a = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
        assert_eq!(d.verify_advert(&a, &st, 500).unwrap_err(), DiscoveryError::LayersOutOfModel);

        let mut d = directory();
        let (full, st) = advert(51, None, 10, 100, 500); // layers 0..2
        d.ingest_verified(&full, &st, 500).unwrap();
        let (ed, pq) = keys(52);
        let mut p = payload(&ed, 52, None, 0, 0, 500);
        p.hosted_layers = HostedLayers::Range { first: 0, count: 1 };
        let partial = SignedWorkerAdvert::sign(p, &ed, &pq).unwrap();
        d.ingest_verified(&partial, &chain_state([52; 32], &ed, &pq, 1, 0, 1_000_000), 500).unwrap();
        for nonce in 0..64 {
            assert_eq!(d.select_primary_hosting(&[1; 32], nonce, Some((1, 1))).unwrap().operator, [51; 32]);
        }
    }

    /// Sec. 4: price 0 / load 0 adverts from many endpoints took almost every draw.
    #[test]
    fn zero_price_sybil_endpoints_cannot_monopolize_primary_selection() {
        let mut d = directory();
        for seed in [60u8, 61] {
            let (a, st) = advert_with(seed, &format!("http://honest-{seed}.test"), None, 10, 500, 500, 1_000);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        for i in 0..MAX_ENDPOINTS_PER_OPERATOR {
            let (a, st) = advert_with(62, &format!("http://sybil-{i}.test"), None, 0, 0, 500, 1_000);
            d.ingest_verified(&a, &st, 500).unwrap();
        }
        let (extra, st) = advert_with(62, "http://sybil-extra.test", None, 0, 0, 500, 1_000);
        assert_eq!(d.ingest_verified(&extra, &st, 500).unwrap_err(), DiscoveryError::OperatorEndpointCap);
        let draws = 3_000u64;
        let sybil = (0..draws).filter(|&i| d.select_primary(&[7; 32], i).unwrap().operator == [62; 32]).count();
        // Equal bonds: each operator's share is 1/3 however many endpoints it lists.
        assert!((800..1_200).contains(&sybil), "sybil drew {sybil} of {draws}");
        // Within an operator, its own cheapest endpoint is used.
        let (cheap, st) = advert_with(60, "http://honest-60-cheap.test", None, 1, 0, 501, 1_000);
        d.ingest_verified(&cheap, &st, 501).unwrap();
        let picked: BTreeSet<_> = (0..draws)
            .map(|i| d.select_primary(&[7; 32], i).unwrap())
            .filter(|w| w.operator == [60; 32])
            .map(|w| w.endpoint.clone())
            .collect();
        assert_eq!(picked, BTreeSet::from(["http://honest-60-cheap.test".to_string()]));
    }

    struct BondChain {
        accounts: BTreeMap<Address, Vec<u8>>,
    }

    impl BondChain {
        fn put(&mut self, program: &Address, st: &OperatorChainState) {
            let op = Address::new_from_array(st.identity.operator);
            let mut id = vec![0u8; OperatorNodeIdentity::LEN];
            st.identity.pack(&mut id).unwrap();
            self.accounts.insert(node_id_pda(program, &op).0, id);
            let mut bond = vec![0u8; OperatorBond::LEN];
            st.bond.pack(&mut bond).unwrap();
            self.accounts.insert(dreggference_sdk::operator_bond_pda(program, &op).0, bond);
            let mut model = vec![0u8; ModelRecord::LEN];
            st.model.pack(&mut model).unwrap();
            self.accounts.insert(dreggference_sdk::model_pda(program, st.model.model_id).0, model);
        }
    }

    impl ChainClient for BondChain {
        fn get_slot(&self) -> Result<u64, ChainError> { Ok(500) }
        fn get_account_info(&self, _: &Address) -> Result<Option<crate::chain::AccountInfoSummary>, ChainError> { Ok(None) }
        fn get_account_data(&self, a: &Address) -> Result<Option<Vec<u8>>, ChainError> { Ok(self.accounts.get(a).cloned()) }
        fn get_account_owner(&self, _: &Address) -> Result<Option<Address>, ChainError> { Ok(None) }
        fn get_lamports(&self, _: &Address) -> Result<u64, ChainError> { Ok(0) }
        fn get_program_accounts(&self, _: &Address, _: &[u8; 8]) -> Result<Vec<crate::chain::ProgramAccount>, ChainError> { Ok(Vec::new()) }
        fn send_and_confirm(&mut self, _: &[solana_instruction::Instruction], _: &dyn solana_signer::Signer, _: &[&dyn solana_signer::Signer]) -> Result<crate::chain::TxReceipt, ChainError> { unreachable!("read-only") }
        fn request_airdrop(&mut self, _: &Address, _: u64) -> Result<String, ChainError> { unreachable!("read-only") }
    }

    /// Sec. 4: bond state was checked at ingest only; an operator that began unbonding stayed
    /// selectable.
    #[test]
    fn live_chain_recheck_drops_an_operator_that_started_unbonding_after_ingest() {
        let program = Address::new_from_array([9; 32]);
        let mut chain = BondChain { accounts: BTreeMap::new() };
        let mut d = directory();
        let mut states = BTreeMap::new();
        for seed in [70u8, 71] {
            let (a, st) = advert(seed, None, 10, 100, 500);
            chain.put(&program, &st);
            d.ingest_from_chain(&chain, &a, 500).unwrap();
            states.insert(seed, st);
        }
        // Operator 70 requests unbonding after its advert was accepted.
        let mut unbonding = states.remove(&70).unwrap();
        unbonding.bond.unbonding_amount = 1;
        chain.put(&program, &unbonding);
        for nonce in 0..32 {
            let w = d.select_primary_live(&chain, &[3; 32], nonce, None, 500).unwrap();
            assert_eq!(w.operator, [71; 32], "nonce {nonce}");
        }
        assert_eq!(d.len(), 1);
        // A wholesale recheck also drops operators whose state can no longer be read.
        chain.accounts.clear();
        assert_eq!(d.revalidate_from_chain(&chain, 500), 1);
        assert!(d.is_empty());
        assert_eq!(d.select_primary_live(&chain, &[3; 32], 0, None, 500).unwrap_err(), DiscoveryError::NoHealthyWorker);
    }
}
