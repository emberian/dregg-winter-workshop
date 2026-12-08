// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Real HTTP/1.1 `Keep-Alive` + Persistent Multiplexed Binary (`DRGBIN01`) transport for `dreggference-node`:
//! - [`WorkerHttpServer`] (`dreggference-node serve`): bounded thread pool (`0` per-request thread spawns),
//!   persistent HTTP/1.1 `Keep-Alive` (`application/json` & `application/octet-stream` `DRGBIN01`) AND raw
//!   multiplexed `DRGBIN01` TCP framing, wavefront background `ksk` pre-staging (`H' * vec(ksk)` off the
//!   critical path), `b*`-only compact downlink (`0 B` of `Y`), multi-row packed `StreamReinsPIRe` with
//!   `Ed448` receipts and `Dispute58` open signatures, post-quantum `PayWord` tick verification, multi-matrix
//!   `ModelManifest` serving, per-escrow credit accounting, and `CLAIM_PQ_TAB_TICKS` settlement.
//! - [`HttpWorkerClient`]: pooled `TCP_NODELAY` `DRGBIN01` + HTTP/1.1 Keep-Alive driver.

use std::collections::{BTreeMap, BTreeSet, VecDeque};
use std::io::{BufRead, BufReader, Read, Write};
use std::net::{SocketAddr, TcpListener, TcpStream};
use std::path::PathBuf;
use std::sync::atomic::{AtomicBool, AtomicU32, AtomicU64, AtomicUsize, Ordering};
use std::sync::{mpsc, Arc, Condvar, Mutex};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use base64::engine::general_purpose::STANDARD as BASE64;
use base64::Engine;
use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    default_packed_block_cols, ksk_upload_dispute58_root, packed_h_matrix_roots_ntt, KskUpload,
    PackedPrestagedMask, PackedStreamServerLayer, PrestagedMask, StreamLayerParams,
    StreamMaskPublic, StreamParams, StreamResponse, Q_STREAM,
};
use dregg_id::ed448::{
    Ed448Signature, Ed448SigningKey, Ed448VerifyingKey, SIGNATURE_LEN as ED448_SIGNATURE_LEN,
};
use dreggference_sdk::pool_tab::{
    build_open_anon_pool_v0_tx, decode_address_lookup_table_addresses,
    ix_verified_open_attestation, pool_payword_chain,
};
use dreggference_sdk::pq_tab::{
    ix_claim_pq_tab_ticks, pq_tab_claim_checkpoints, TabPayees, TabToken,
};
use dreggference_sdk::{anon_pool_pda, anon_pool_vault_pda, pool_nullifier_pda};
use dreggference_wire::anon_pool::{
    spend_ticket_nonce, AnonPoolState, OpenQuorumBuilder, PoolNullifierRecord, PoolOpenClaim,
    PoolVaultState, QuorumReject, POOL_ATTEST_K_MAX_LEGACY_TX,
};
use dreggference_wire::receipt::{manifest_root, sha256, ManifestEntry};
use dreggference_wire::tab_escrow::{OpenPqTabArgs, PoolTabTerms, MAX_CLAIM_STEP_TICKS};
use dreggference_wire::col_dispute::dispute58::host::{
    build_w_mat_tree_from_ptq1_tiles, build_y58_tree,
};
use dreggference_wire::col_dispute::dispute58::ScaleMode;
use dreggference_wire::tab_voucher::{
    AllowanceId, TabId, TabTickFrame, TabTickVerifier, TabTickVoucher,
};
use ed25519_dalek::{Signature, Signer as _, SigningKey, VerifyingKey};
use rayon::prelude::*;
use serde::{Deserialize, Serialize};
use serde_json::{json, Value as JsonValue};
use solana_address::Address;
use solana_compute_budget_interface::ComputeBudgetInstruction;
use solana_hash::Hash;
use solana_keypair::Keypair;
use solana_message::AddressLookupTableAccount;
use solana_signer::Signer;

use crate::binwire::{
    decode_pay_tab_tick_req, encode_pay_tab_tick_req, DrgBinFrame, PackedEd448ReceiptBundle,
    PayTabTickBinResp, QueryBinReq, QueryCompactBinResp, QueryPackedCompactBinReq,
    QueryPackedCompactBinResp, StageKskBin, StagePackedKskBin, DRGBIN_MAGIC,
    FLAG_COMPACT_BSTAR_ONLY, FLAG_HAS_D58_OPEN_SIGS, FLAG_HAS_ED448_RECEIPT, FLAG_MANIFEST_MATRIX,
    FLAG_PACKED_MULTI_ROW, OP_CLAIM_TAB, OP_ERROR, OP_INFO, OP_PAY_TAB_TICK, OP_QUERY_COMPACT,
    OP_QUERY_PACKED_COMPACT, OP_RESP_BIT, OP_STAGE_KSK, OP_STAGE_PACKED_KSK, OP_STREAM_PARAMS,
};
use crate::chain::{derive_ata, ChainClient, RpcChainClient};
use crate::channel::{
    absolute_voucher, decode_baggy_pk, hex_decode_fixed, hex_encode, local_tick, AnonPoolLedger,
    AnonPoolPolicyConfig, PqTabWorker, MAX_POOL_BUNDLE_BYTES, MAX_POOL_PQ_SIG_BYTES,
};
use crate::connections::Permit;
use crate::inference::{
    stream_query_from_bytes, Ptq1MatrixWorker, SecurityTier, StreamReinsPireServer,
};
use crate::stream_dispute::{
    produce_packed_row_d58_sigs_and_defenses, produce_signed_stream_receipt_from_scan,
    SignedStreamReceipt, StreamWorkerDefense, SIGNED_STREAM_RECEIPT_WIRE_BYTES,
};
use crate::worker_ed448::{WorkerEd448Signer, WorkerSignerError, WorkerStreamReceipt};
use crate::NodeError;

const MAX_HTTP_BODY: usize = 32 * 1024 * 1024;
const WORKER_POOL_THREADS: usize = 16;
/// `Dispute58` defenses retained per escrow (times `8` escrows) before eviction.
const MAX_DEFENSE_CACHE_PER_TAB: usize = 32;
/// Maximum base64 length of a `DRGDEL02` anonymous-pool bundle (`768 KiB` decoded).
const MAX_POOL_BUNDLE_B64_LEN: usize = MAX_POOL_BUNDLE_BYTES.div_ceil(3) * 4 + 4;
const MAX_POOL_PQ_SIG_B64_LEN: usize = MAX_POOL_PQ_SIG_BYTES.div_ceil(3) * 4 + 4;
/// Maximum JSON response body accepted from an attestation peer (`4 KiB`).
const MAX_ATTEST_RESPONSE_BYTES: usize = 4096;
/// Global cap on concurrent outbound peer-attestation threads (prevents thread-exhaustion DoS).
const MAX_GLOBAL_PEER_THREADS: usize = 64;
/// Maximum concurrent background wavefront prestage threads per worker process.
const MAX_PRESTAGE_THREADS: usize = 8;
/// Maximum cached sessions / escrows per worker before refusing new entries (memory cap).
const MAX_SESSIONS: usize = 4096;
const MAX_TABS: usize = 4096;
/// Unpaid queries a worker extends to one escrow. A billed query of fee `f` is served only while
/// `answered_fee + f <= accrued_payout + TAB_CREDIT_QUERIES * f`: with the bound at one, every
/// earlier answer on the escrow must already be covered by verified ticks, so the worker's
/// exposure never exceeds the fee of the single answer it is waiting to be paid for.
pub const TAB_CREDIT_QUERIES: u64 = 1;
/// Timeout waiting for background wavefront prestage so a stalled/failed prestage never deadlocks.
const PRESTAGE_WAIT_TIMEOUT: Duration = Duration::from_secs(60);
pub const STREAM_CRS: [u8; 32] = *b"dreggference/stream-reinspire/v1";

static ACTIVE_PEER_THREADS: AtomicUsize = AtomicUsize::new(0);
static ACTIVE_PRESTAGE_THREADS: AtomicUsize = AtomicUsize::new(0);

/// RAII counter slot for bounding background thread concurrency.
struct ThreadSlot(&'static AtomicUsize);

impl ThreadSlot {
    fn try_acquire(counter: &'static AtomicUsize, max: usize) -> Option<Self> {
        let mut cur = counter.load(Ordering::Acquire);
        loop {
            if cur >= max {
                return None;
            }
            match counter.compare_exchange_weak(cur, cur + 1, Ordering::AcqRel, Ordering::Acquire) {
                Ok(_) => return Some(Self(counter)),
                Err(next) => cur = next,
            }
        }
    }
}

impl Drop for ThreadSlot {
    fn drop(&mut self) {
        self.0.fetch_sub(1, Ordering::AcqRel);
    }
}

// -----------------------------------------------------------------------------------------------
// Bounded Connection Worker Pool (`0` per-request thread spawns)
// -----------------------------------------------------------------------------------------------

struct ConnPool<T: Send + 'static> {
    queue: Arc<(Mutex<VecDeque<T>>, Condvar)>,
    closed: Arc<AtomicBool>,
    workers: Vec<JoinHandle<()>>,
}

impl<T: Send + 'static> ConnPool<T> {
    fn new<F>(threads: usize, handler: F) -> Self
    where
        F: Fn(T) + Send + Sync + 'static,
    {
        let queue = Arc::new((Mutex::new(VecDeque::new()), Condvar::new()));
        let closed = Arc::new(AtomicBool::new(false));
        let handler = Arc::new(handler);
        let mut workers = Vec::with_capacity(threads);
        for _ in 0..threads {
            let q = Arc::clone(&queue);
            let cl = Arc::clone(&closed);
            let h = Arc::clone(&handler);
            workers.push(thread::spawn(move || loop {
                let item = {
                    let (lock, cv) = &*q;
                    let mut guard = lock.lock().unwrap();
                    while guard.is_empty() && !cl.load(Ordering::Relaxed) {
                        guard = cv.wait(guard).unwrap();
                    }
                    guard.pop_front()
                };
                match item {
                    Some(job) => h(job),
                    None if cl.load(Ordering::Relaxed) => break,
                    None => {}
                }
            }));
        }
        Self {
            queue,
            closed,
            workers,
        }
    }

    fn submit(&self, item: T) {
        let (lock, cv) = &*self.queue;
        let mut guard = lock.lock().unwrap();
        guard.push_back(item);
        cv.notify_one();
    }

    fn shutdown(mut self) {
        self.closed.store(true, Ordering::Relaxed);
        self.queue.1.notify_all();
        for w in self.workers.drain(..) {
            let _ = w.join();
        }
    }
}

// -----------------------------------------------------------------------------------------------
// JSON/Base64 HTTP Wire Payloads (preserved for HTTP/1.1 Keep-Alive & browser callers)
// -----------------------------------------------------------------------------------------------

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct WorkerInfoResponse {
    pub status: String,
    pub worker_pubkey: String,
    pub program_id: String,
    pub model_id: u64,
    pub dim_k: u32,
    pub dim_n: u32,
    #[serde(default = "default_one_u32")]
    pub num_layers: u32,
    pub weight_root_hex: String,
    pub security_tier: String,
    pub fee_per_prompt: u64,
    pub stream_enabled: bool,
    #[serde(default = "default_true")]
    pub drgbin_enabled: bool,
    #[serde(default)]
    pub prestaged_hits: u64,
    #[serde(default)]
    pub ed448_pubkey_hex: Option<String>,
}

fn default_one_u32() -> u32 {
    1
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct StreamParamsWire {
    pub security_bits: u32,
    pub ring_n: usize,
    pub q_bits: u32,
    pub z_bits: u32,
    pub ell: usize,
    pub seed_hex: String,
    pub layer: u64,
    pub k: usize,
    pub n_cols: usize,
    pub delta_bits: u32,
    pub msg_abs_max: i64,
    pub col_l1_max: u64,
    pub col_l2sq_max: u64,
    pub max_rows: usize,
    pub noise_bound: u64,
    pub w_digest_hex: String,
    pub mask_digest_hex: String,
    pub a1_b64: Vec<String>,
    pub a2_b64: Vec<String>,
}

impl StreamParamsWire {
    pub fn from_server(tier: SecurityTier, srv: &StreamReinsPireServer) -> Self {
        let lp = &srv.layer.public;
        Self {
            security_bits: tier.bits(),
            ring_n: lp.params.n,
            q_bits: lp.params.q_bits,
            z_bits: lp.params.z_bits,
            ell: lp.params.ell,
            seed_hex: hex_encode(&lp.seed),
            layer: lp.layer,
            k: lp.k,
            n_cols: lp.n_cols,
            delta_bits: lp.delta_bits,
            msg_abs_max: lp.msg_abs_max,
            col_l1_max: lp.col_l1_max,
            col_l2sq_max: lp.col_l2sq_max,
            max_rows: lp.max_rows,
            noise_bound: lp.noise_bound,
            w_digest_hex: hex_encode(&lp.w_digest),
            mask_digest_hex: hex_encode(&lp.mask_digest),
            a1_b64: srv
                .mask_public
                .a1
                .iter()
                .map(|p| encode_u64_slice(p))
                .collect(),
            a2_b64: srv
                .mask_public
                .a2
                .iter()
                .map(|p| encode_u64_slice(p))
                .collect(),
        }
    }

    pub fn to_layer_and_mask(
        &self,
        allow_insecure_test: bool,
    ) -> Result<(StreamLayerParams, StreamMaskPublic), NodeError> {
        let params = if self.ring_n == 2048 && self.security_bits == 80 {
            SecurityTier::Everyday80.stream_profile().params()
        } else if self.ring_n == 4096 && self.security_bits == 128 {
            SecurityTier::Standard128.stream_profile().params()
        } else if allow_insecure_test {
            StreamParams::insecure_test(self.ring_n)
        } else {
            return Err(NodeError::Serialization(format!(
                "refusing non-production StreamReinsPIRe ring_n={}",
                self.ring_n
            )));
        };
        let lp = StreamLayerParams {
            params,
            seed: hex_decode_fixed::<32>(&self.seed_hex).map_err(NodeError::Serialization)?,
            layer: self.layer,
            k: self.k,
            n_cols: self.n_cols,
            delta_bits: self.delta_bits,
            msg_abs_max: self.msg_abs_max,
            col_l1_max: self.col_l1_max,
            col_l2sq_max: self.col_l2sq_max,
            max_rows: self.max_rows,
            noise_bound: self.noise_bound,
            w_digest: hex_decode_fixed::<32>(&self.w_digest_hex)
                .map_err(NodeError::Serialization)?,
            mask_digest: hex_decode_fixed::<32>(&self.mask_digest_hex)
                .map_err(NodeError::Serialization)?,
        };
        let a1 = self
            .a1_b64
            .iter()
            .map(|s| decode_u64_slice(s))
            .collect::<Result<Vec<_>, _>>()?;
        let a2 = self
            .a2_b64
            .iter()
            .map(|s| decode_u64_slice(s))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((lp, StreamMaskPublic { a1, a2 }))
    }
}

#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct KskUploadRequest {
    pub session_id: String,
    pub rows_b_b64: Vec<Vec<String>>,
    #[serde(default)]
    pub matrix_idx: u32,
}

/// Request payload for `POST /query`: one stream query billed to the `DRGTAB01` escrow `tab_hex`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryRequest {
    pub tab_hex: String,
    pub seq: u64,
    pub fee: u64,
    /// Slot floor the worker's receipt must not be dated below.
    pub min_slot: u64,
    pub m_rows: u32,
    /// The `STREAM_Q_BITS`-packed stream query of session `session_id`.
    pub query_b64: String,
    pub session_id: String,
    #[serde(default)]
    pub matrix_idx: u32,
}

/// Response payload for `POST /query`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct QueryResponse {
    /// The worker's `296 B` signed `StreamReceipt`.
    pub receipt_hex: String,
    /// The `StreamResponse` (`b*` at `STREAM_Q_BITS` bits and the `y_root`).
    pub stream_b64: String,
}

impl QueryResponse {
    pub fn to_signed(&self) -> Result<(SignedStreamReceipt, StreamResponse), NodeError> {
        let receipt = hex_decode_fixed::<SIGNED_STREAM_RECEIPT_WIRE_BYTES>(&self.receipt_hex)
            .ok()
            .and_then(|b| SignedStreamReceipt::from_bytes(&b))
            .ok_or_else(|| NodeError::Serialization("malformed SignedStreamReceipt".into()))?;
        let stream = BASE64
            .decode(&self.stream_b64)
            .ok()
            .and_then(|b| StreamResponse::from_bytes(&b))
            .ok_or_else(|| NodeError::Serialization("malformed StreamResponse".into()))?;
        Ok((receipt, stream))
    }
}

/// Request payload for `POST /v1/tab/register`: ask the worker to read the `DRGTAB01` escrow at
/// `tab_hex` from the chain and start verifying its ticks.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabRegisterRequest {
    pub tab_hex: String,
}

/// Request payload for `POST /v1/tab/tick`: one `108 B` `DTIK0001` frame.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabTickRequest {
    pub tick_hex: String,
}

/// Response payload for `POST /v1/tab/register` and `POST /v1/tab/tick`: the escrow's highest
/// verified tick and what it pays, both as the escrow numbers them.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct TabTickResponse {
    pub delta_ticks: u32,
    pub highest_tick: u32,
    pub accrued_payout: u64,
}

/// Request payload for `POST /v1/tab/claim`: land the worker's highest verified voucher of
/// `tab_hex` on chain.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabClaimRequest {
    pub tab_hex: String,
}

/// Response payload for `POST /v1/tab/claim`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct TabClaimResponse {
    /// The escrow's `settled_tick` after the claim.
    pub settled_tick: u32,
    /// Ticks this claim settled (`0` if the voucher was already settled).
    pub claimed_ticks: u32,
    /// Gross atomic units those ticks pay, before the royalty / treasury split.
    pub payout: u64,
    /// One `CLAIM_PQ_TAB_TICKS` checkpoint transaction per signature, in order.
    pub signatures: Vec<String>,
    pub compute_units: u64,
}

fn default_direct_funding_mode() -> String {
    "direct".into()
}

/// Request payload for `POST /v1/pool/deposit`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolDepositRequest {
    pub pool_id_hex: String,
    pub id_leaf_hex: String,
    pub amount: u64,
    #[serde(default = "default_direct_funding_mode")]
    pub funding_mode: String,
    #[serde(default)]
    pub qsag_spend_ix_b64: Option<String>,
    #[serde(default)]
    pub qsag_profile: Option<u8>,
}

/// Response payload for `POST /v1/pool/deposit`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolDepositResponse {
    pub pool_id_hex: String,
    pub pool_pda: String,
    pub pool_vault_pda: String,
    pub depth: u8,
    pub denomination: u64,
    pub leaf_index: u32,
    pub pool_root_hex: String,
    pub next_leaf_index: u32,
    pub deposit_ix_data_b64: String,
}

/// Optional JSON request payload for `POST /v1/pool/merkle-proof`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolMerkleProofRequest {
    pub pool_id_hex: String,
    pub leaf_index: u32,
}

/// Response payload for `GET|POST /v1/pool/merkle-proof`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolMerkleProofResponse {
    pub pool_id_hex: String,
    pub depth: u8,
    pub denomination: u64,
    pub leaf_index: u32,
    /// Root matched by `merkle_sibs_hex`/`merkle_dirs`: automatically
    /// `checkpoint_root_covering(leaf_index)` once available (`4,096`-deposit eviction resistance),
    /// otherwise the fast-ring `current_root`.
    pub pool_root_hex: String,
    pub spend_ticket_nonce_hex: String,
    pub merkle_sibs_hex: Vec<String>,
    pub merkle_dirs: Vec<bool>,
    /// `true` when `pool_root_hex` is a `DRGPOOL2` checkpoint root (`4,096`-deposit lifetime).
    #[serde(default)]
    pub is_checkpoint_root: bool,
    /// Newest `DRGPOOL2` checkpoint root covering `leaf_index`, if one has been reached.
    #[serde(default)]
    pub checkpoint_root_hex: Option<String>,
    /// Live head root of the pool at response time.
    #[serde(default)]
    pub current_root_hex: Option<String>,
}

/// The `92 B` `PoolTabTerms` of an anonymous-pool open, as JSON.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolTabTermsWire {
    pub pay_root_hex: String,
    pub payer_pq_root_hex: String,
    pub max_ticks: u32,
    pub expiry_slot: u64,
    pub claim_grace_slots: u64,
    pub model_id: u64,
}

impl PoolTabTermsWire {
    pub fn from_terms(terms: &PoolTabTerms) -> Self {
        Self {
            pay_root_hex: hex_encode(&terms.pay_root),
            payer_pq_root_hex: hex_encode(&terms.payer_pq_root),
            max_ticks: terms.max_ticks,
            expiry_slot: terms.expiry_slot,
            claim_grace_slots: terms.claim_grace_slots,
            model_id: terms.model_id,
        }
    }

    pub fn to_terms(&self) -> Result<PoolTabTerms, String> {
        Ok(PoolTabTerms {
            pay_root: hex_decode_fixed::<32>(&self.pay_root_hex)?,
            payer_pq_root: hex_decode_fixed::<32>(&self.payer_pq_root_hex)?,
            max_ticks: self.max_ticks,
            expiry_slot: self.expiry_slot,
            claim_grace_slots: self.claim_grace_slots,
            model_id: self.model_id,
        })
    }
}

/// Request payload for `POST /v1/pool/open-tab`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolOpenTabRequest {
    pub pool_id_hex: String,
    /// Base64-encoded canonical `DRGDEL02` v4 `PoolDelegationBundle`, whose statement commits the
    /// escrow address of `terms` and binds per-deposit `Baggy` `pq_key_id` inside `id_leaf`.
    pub bundle_b64: String,
    /// Hex-encoded 64-byte per-deposit `Baggy` (`SHA3_128F`) public key (`pk_seed || pk_root`).
    /// Omitting it is refused fail-closed with `403 PqLegMissing`.
    #[serde(default)]
    pub pq_key_hex: Option<String>,
    /// Base64-encoded conjunctive `Baggy` (`SHA3_128F`) signature over
    /// `"DRGPOOL/ANON-PQ-LEG/v1" || pool_id || pq_key_id || nullifier || challenge`.
    /// Omitting it is refused fail-closed with `403 PqLegMissing`.
    #[serde(default)]
    pub pq_signature_b64: Option<String>,
    /// Escrow terms; the deposit is the pool denomination and `payer_pq_root` must equal `pq_key_id`.
    pub terms: PoolTabTermsWire,
    /// Fresh unlinkable refund owner pubkey (32-byte hex; defaults to `pk_chan` if omitted).
    #[serde(default)]
    pub refund_owner_hex: Option<String>,
    /// Slot the open is made at: the escrow must expire after it, and the off-chain
    /// `PoolNullifierRecord` is stamped with it.
    pub current_slot: u64,
    /// Collect the pool's `k`-of-`M` attestation quorum (this node's own signature, if it is
    /// pinned, plus the pool's `attest_peers` asked in parallel) and, if this node has an RPC URL
    /// configured, submit `[Ed25519SigVerify attestation, OPEN_ANON_POOL_TAB]` on Solana.
    #[serde(default)]
    pub submit_onchain: bool,
}

/// Request payload for `POST /v1/pool/attest-open`: the bundle + conjunctive `Baggy` PQ leg of an
/// open whose escrow pays the node `worker` under `terms`, which an attester verifies and signs.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolAttestOpenRequest {
    pub pool_id_hex: String,
    pub bundle_b64: String,
    #[serde(default)]
    pub pq_key_hex: Option<String>,
    #[serde(default)]
    pub pq_signature_b64: Option<String>,
    pub terms: PoolTabTermsWire,
    #[serde(default)]
    pub refund_owner_hex: Option<String>,
    pub current_slot: u64,
    /// The serving worker's pubkey (32-byte hex): the escrow address, and so the claim, binds it.
    pub worker_hex: String,
    /// The serving worker's `OperatorNodeIdentity::operator_id` (32-byte hex), likewise bound.
    pub worker_ed448_id_hex: String,
}

/// Response payload for `POST /v1/pool/attest-open`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolAttestOpenResponse {
    pub pool_id_hex: String,
    /// This attester's Ed25519 pubkey (32-byte hex).
    pub attester_hex: String,
    /// Its signature (64-byte hex) over the claim's `VERIFIED_OPEN` message.
    pub signature_hex: String,
}

/// Response payload for `POST /v1/pool/open-tab`.
#[derive(Clone, Debug, Serialize, Deserialize)]
pub struct PoolOpenTabResponse {
    pub pool_id_hex: String,
    pub pool_pda: String,
    pub pool_vault_pda: String,
    pub nullifier_pda: String,
    /// The opened `DRGTAB01` escrow (base58) and the same address as hex.
    pub tab: String,
    pub tab_hex: String,
    /// The full `197 B` `OPEN_PQ_TAB` terms the escrow was opened with.
    pub open_args_hex: String,
    pub refund_owner_hex: String,
    pub chan_nym_hex: String,
    pub nullifier_hex: String,
    pub pool_root_hex: String,
    pub denomination: u64,
    pub spent_slot: u64,
    pub open_tab_ix_data_b64: String,
    /// The `VERIFIED_OPEN` message (`226 B`) pinned attesters sign for this open.
    pub attestation_message_b64: String,
    /// This node's `pubkey || signature` (96-byte hex) over the message, if it is a pinned attester.
    #[serde(default)]
    pub node_attestation_hex: Option<String>,
    /// The `k` attestations (`pubkey || signature`, 96-byte hex) of the quorum `submit_onchain`
    /// collected, in arrival order.
    #[serde(default)]
    pub quorum_attestations_hex: Vec<String>,
    /// Peers whose answers were evidence against them while collecting (`url: reason`).
    #[serde(default)]
    pub blamed_peers: Vec<String>,
    #[serde(default)]
    pub tx_signature: Option<String>,
}

fn default_true() -> bool {
    true
}

fn encode_u64_slice(vals: &[u64]) -> String {
    let mut raw = Vec::with_capacity(vals.len() * 8);
    for &v in vals {
        raw.extend_from_slice(&v.to_le_bytes());
    }
    BASE64.encode(raw)
}

fn decode_u64_slice(s: &str) -> Result<Vec<u64>, NodeError> {
    let raw = BASE64
        .decode(s)
        .map_err(|e| NodeError::Serialization(e.to_string()))?;
    if raw.len() % 8 != 0 {
        return Err(NodeError::Serialization(
            "u64 slice length not multiple of 8".into(),
        ));
    }
    Ok(raw
        .chunks_exact(8)
        .map(|c| u64::from_le_bytes(c.try_into().unwrap()))
        .collect())
}

// -----------------------------------------------------------------------------------------------
// Persistent HTTP/1.1 `Keep-Alive` Framing (`application/json` & `application/octet-stream`)
// -----------------------------------------------------------------------------------------------

#[derive(Debug)]
struct HttpReq {
    method: String,
    path: String,
    content_type: String,
    keep_alive: bool,
    body: Vec<u8>,
}

fn write_http_response(
    stream: &mut TcpStream,
    status: &str,
    content_type: &str,
    body: &[u8],
    keep_alive: bool,
) -> std::io::Result<()> {
    let conn = if keep_alive { "keep-alive" } else { "close" };
    let header = format!(
        "HTTP/1.1 {status}\r\nContent-Type: {content_type}\r\nContent-Length: {}\r\nConnection: {conn}\r\n\r\n",
        body.len()
    );
    stream.write_all(header.as_bytes())?;
    stream.write_all(body)?;
    stream.flush()
}

fn read_http_request_keepalive(
    reader: &mut BufReader<TcpStream>,
) -> std::io::Result<Option<HttpReq>> {
    let mut req_line = String::new();
    let n = {
        let mut limited = reader.take(8192);
        limited.read_line(&mut req_line)?
    };
    if n == 0 {
        return Ok(None);
    }
    let mut parts = req_line.split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let version = parts.next().unwrap_or("HTTP/1.1");
    let mut keep_alive = !version.eq_ignore_ascii_case("HTTP/1.0");
    let mut content_len: Option<usize> = None;
    let mut content_type = String::new();
    let mut header_bytes = n;
    let mut header_count = 0usize;
    loop {
        let mut line = String::new();
        let ln = {
            let mut limited = reader.take(8192);
            limited.read_line(&mut line)?
        };
        if ln == 0 || line == "\r\n" || line == "\n" {
            break;
        }
        header_bytes += ln;
        header_count += 1;
        if header_bytes > 32 * 1024 || header_count > 128 {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "HTTP headers too large",
            ));
        }
        if let Some((k, v)) = line.split_once(':') {
            let k = k.trim();
            let v = v.trim();
            if k.eq_ignore_ascii_case("transfer-encoding") {
                // Fail closed on Transfer-Encoding (chunked/etc.) to prevent HTTP request smuggling.
                return Err(std::io::Error::new(
                    std::io::ErrorKind::InvalidData,
                    "Transfer-Encoding is not supported",
                ));
            } else if k.eq_ignore_ascii_case("content-length") {
                let len = v.parse::<usize>().map_err(|_| {
                    std::io::Error::new(
                        std::io::ErrorKind::InvalidData,
                        "malformed Content-Length header",
                    )
                })?;
                if let Some(prev) = content_len {
                    if prev != len {
                        return Err(std::io::Error::new(
                            std::io::ErrorKind::InvalidData,
                            "conflicting duplicate Content-Length headers",
                        ));
                    }
                }
                content_len = Some(len);
            } else if k.eq_ignore_ascii_case("content-type") {
                content_type = v.to_ascii_lowercase();
            } else if k.eq_ignore_ascii_case("connection") {
                if v.eq_ignore_ascii_case("close") {
                    keep_alive = false;
                } else if v.eq_ignore_ascii_case("keep-alive") {
                    keep_alive = true;
                }
            }
        }
    }
    let content_len = content_len.unwrap_or(0);
    if content_len > MAX_HTTP_BODY {
        return Err(std::io::Error::new(
            std::io::ErrorKind::InvalidData,
            "body exceeds 32 MiB limit",
        ));
    }
    // Read incrementally (never pre-allocate 32 MiB up front before receiving bytes, preventing
    // single-packet OOM DoS from stalled clients advertising a huge Content-Length).
    let mut body = Vec::with_capacity(content_len.min(64 * 1024));
    if content_len > 0 {
        let mut remaining = content_len;
        let mut chunk = [0u8; 16 * 1024];
        while remaining > 0 {
            let want = remaining.min(chunk.len());
            let got = reader.read(&mut chunk[..want])?;
            if got == 0 {
                return Err(std::io::Error::new(
                    std::io::ErrorKind::UnexpectedEof,
                    "truncated HTTP request body",
                ));
            }
            body.extend_from_slice(&chunk[..got]);
            remaining -= got;
        }
    }
    Ok(Some(HttpReq {
        method,
        path,
        content_type,
        keep_alive,
        body,
    }))
}

// -----------------------------------------------------------------------------------------------
// Real Worker Server (`dreggference-node serve`): Persistent `DRGBIN01` + HTTP/1.1 `Keep-Alive`
// -----------------------------------------------------------------------------------------------

/// Persistent Ed448 anti-equivocation signer configuration for [`WorkerHttpServer`].
pub struct WorkerEd448PersistentConfig {
    pub signing_key: Ed448SigningKey,
    pub epoch: u64,
    pub pq_root: [u8; 32],
    pub journal_path: PathBuf,
    pub max_entries: usize,
}

impl std::fmt::Debug for WorkerEd448PersistentConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("WorkerEd448PersistentConfig")
            .field(
                "verifying_key",
                &hex_encode(self.signing_key.verifying_key().as_bytes()),
            )
            .field("signing_key", &"<redacted>")
            .field("epoch", &self.epoch)
            .field("pq_root", &hex_encode(&self.pq_root))
            .field("journal_path", &self.journal_path)
            .field("max_entries", &self.max_entries)
            .finish()
    }
}

pub struct WorkerServerConfig {
    pub program_id: Address,
    pub model_id: u64,
    pub worker_keypair: Keypair,
    pub weights: Ptq1MatrixWorker,
    /// Optional additional matrices for multi-matrix `ModelManifest` serving (index `1..num_layers`).
    pub extra_matrices: Vec<Ptq1MatrixWorker>,
    pub security: SecurityTier,
    pub stream_params_override: Option<StreamParams>,
    pub fee_per_prompt: u64,
    pub rpc_url: Option<String>,
    /// Optional adversarial fault `(row, col)` adding `+1 mod Q_STREAM` to `b*` (fraud-slashing tests only).
    pub cheat_cell: Option<(usize, usize)>,
    /// Optional crash-persistent Ed448 anti-equivocation signer opened via
    /// [`WorkerEd448Signer::open_persistent`].
    pub ed448_signer: Option<WorkerEd448PersistentConfig>,
}

/// Adversarial fault injection mode for packed multi-row `OP_QUERY_PACKED_COMPACT` testing.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PackedCheatMode {
    /// Follow `WorkerServerConfig::cheat_cell` if configured, otherwise honest.
    None,
    /// Force honest packed execution on all matrices (overrides `WorkerServerConfig::cheat_cell`).
    Honest,
    /// Case A packing fault: corrupts `b*[row, col] += delta mod Q_STREAM` while keeping `Y` honest.
    CorruptBStar {
        matrix_idx: Option<usize>,
        row: usize,
        col: usize,
        delta: u64,
    },
    /// Case B matmul fault: corrupts BOTH `Y[row, col] += delta` AND `b*[row, col] += delta mod Q_STREAM`.
    CorruptYAndBStar {
        matrix_idx: Option<usize>,
        row: usize,
        col: usize,
        delta: u64,
    },
}

struct PackedMatrixServer {
    layer: PackedStreamServerLayer,
    w_mat_root: [u8; 32],
    h_mat_roots_per_row: Vec<[u8; 32]>,
    case_a_len: u32,
}

struct MatrixSlot {
    weights: Ptq1MatrixWorker,
    stream: Option<Arc<StreamReinsPireServer>>,
    int_weight: Option<Arc<IntWeight>>,
    w_mat_root: Option<[u8; 32]>,
    packed: Mutex<BTreeMap<(usize, usize), Arc<PackedMatrixServer>>>,
}

struct StagedSession {
    uploads: Vec<KskUpload>,
    prestaged: Arc<(Mutex<BTreeMap<usize, Result<Arc<PrestagedMask>, String>>>, Condvar)>,
    started: Mutex<BTreeSet<usize>>,
}

struct StagedPackedSession {
    packed_rows: usize,
    explicit_block_cols: usize,
    upload: KskUpload,
    prestaged: Arc<(Mutex<BTreeMap<usize, Result<Arc<PackedPrestagedMask>, String>>>, Condvar)>,
    started: Mutex<BTreeSet<usize>>,
}

/// One registered `DRGTAB01` escrow: its tick verifier and what the worker has billed to it.
struct TabAccount {
    /// Verifies the chain above the on-chain checkpoint the escrow had at registration: its tick
    /// `k` is the escrow's tick `settled_tick + k`.
    verifier: TabTickVerifier,
    settled_tick: u32,
    /// The escrow account claims land on. The table is keyed by the escrow's `payword_id`, which
    /// is this address unless the escrow is pool-funded.
    address: Address,
    /// Fees of every query answered on this escrow since registration.
    answered_fee: u64,
    /// Sequence number of the latest query answered (`0` before the first).
    last_seq: u64,
}

impl TabAccount {
    fn highest_tick(&self) -> u32 {
        self.settled_tick + self.verifier.highest_tick()
    }

    /// What the escrow's highest verified tick pays in total, as the escrow numbers it.
    fn total_payout(&self) -> u64 {
        u64::from(self.highest_tick()).saturating_mul(self.verifier.unit_price())
    }
}

/// A query fee charged to an escrow before the query runs. Dropped without [`Self::keep`] (the
/// query failed), the charge and its sequence number are returned.
struct TabCharge<'a> {
    state: &'a WorkerState,
    key: (TabId, AllowanceId),
    fee: u64,
    seq: u64,
    prev_seq: u64,
    kept: bool,
}

impl TabCharge<'_> {
    fn keep(mut self) {
        self.kept = true;
    }
}

impl Drop for TabCharge<'_> {
    fn drop(&mut self) {
        if self.kept {
            return;
        }
        if let Some(acct) = self.state.tab_verifiers.lock().unwrap().get_mut(&self.key) {
            acct.answered_fee = acct.answered_fee.saturating_sub(self.fee);
            if acct.last_seq == self.seq {
                acct.last_seq = self.prev_seq;
            }
        }
    }
}

struct WorkerState {
    program_id: Address,
    model_id: u64,
    worker_kp: Keypair,
    worker_sk: SigningKey,
    receipt_pq: crate::receipt_pq::ReceiptPqKey,
    stream_params: StreamParams,
    matrices: Vec<MatrixSlot>,
    manifest_root: [u8; 32],
    security: SecurityTier,
    fee_per_prompt: u64,
    rpc_url: Option<String>,
    cheat_cell: Option<(usize, usize)>,
    packed_cheat: Mutex<PackedCheatMode>,
    sessions: Mutex<BTreeMap<String, Arc<StagedSession>>>,
    packed_sessions: Mutex<BTreeMap<String, Arc<StagedPackedSession>>>,
    /// `Dispute58` defenses of answered queries, by `(tab, seq)`.
    packed_defense_cache: Mutex<BTreeMap<([u8; 32], u64), Vec<StreamWorkerDefense>>>,
    tab_verifiers: Mutex<BTreeMap<(TabId, AllowanceId), TabAccount>>,
    anon_pools: Mutex<BTreeMap<[u8; 32], Arc<Mutex<AnonPoolLedger>>>>,
    prestaged_hits: AtomicU64,
    packed_queries_served: AtomicU64,
    total_tab_ticks_verified: AtomicU64,
    ed448_signer: Option<Mutex<WorkerEd448Signer>>,
}

impl WorkerState {
    fn matrix(&self, idx: usize) -> Result<&MatrixSlot, String> {
        self.matrices
            .get(idx)
            .ok_or_else(|| format!("matrix_idx {idx} out of range (num_layers={})", self.matrices.len()))
    }

    /// Spawn off-critical-path wavefront `prestage_mask` (`H' * vec(ksk)`) for `matrix_idx`
    /// (and next matrix in a multi-matrix manifest!) as soon as `ksk` is staged.
    fn trigger_wavefront_prestage(
        &self,
        session: &Arc<StagedSession>,
        start_matrix: usize,
    ) {
        let mut to_run = Vec::new();
        {
            let mut started = session.started.lock().unwrap();
            for m_idx in start_matrix..self.matrices.len() {
                if started.insert(m_idx) {
                    if let Some(ref srv) = self.matrices[m_idx].stream {
                        to_run.push((m_idx, Arc::clone(srv)));
                    }
                }
            }
        }
        if to_run.is_empty() {
            return;
        }
        let uploads = session.uploads.clone();
        let prestaged = Arc::clone(&session.prestaged);
        let run_work = move || {
            for (m_idx, srv) in to_run {
                let res = srv
                    .prestage(&uploads)
                    .map(Arc::new)
                    .map_err(|e| e.to_string());
                let (lock, cv) = &*prestaged;
                let mut map = lock.lock().unwrap();
                map.insert(m_idx, res);
                cv.notify_all();
            }
        };
        if let Some(slot) = ThreadSlot::try_acquire(&ACTIVE_PRESTAGE_THREADS, MAX_PRESTAGE_THREADS) {
            thread::spawn(move || {
                let _slot = slot;
                run_work();
            });
        } else {
            // Bounded concurrency fallback: execute inline instead of unbounded thread fan-out.
            run_work();
        }
    }

    fn stage_session_ksk(&self, session_id: String, uploads: Vec<KskUpload>, matrix_idx: usize) {
        let staged = Arc::new(StagedSession {
            uploads,
            prestaged: Arc::new((Mutex::new(BTreeMap::new()), Condvar::new())),
            started: Mutex::new(BTreeSet::new()),
        });
        {
            let mut sessions = self.sessions.lock().unwrap();
            if sessions.len() >= MAX_SESSIONS && !sessions.contains_key(&session_id) {
                if let Some(oldest) = sessions.keys().next().cloned() {
                    sessions.remove(&oldest);
                }
            }
            sessions.insert(session_id, Arc::clone(&staged));
        }
        self.trigger_wavefront_prestage(&staged, matrix_idx.min(self.matrices.len().saturating_sub(1)));
    }

    fn wait_prestaged(
        &self,
        session: &Arc<StagedSession>,
        matrix_idx: usize,
    ) -> Result<Arc<PrestagedMask>, String> {
        self.trigger_wavefront_prestage(session, matrix_idx);
        let deadline = Instant::now() + PRESTAGE_WAIT_TIMEOUT;
        let (lock, cv) = &*session.prestaged;
        let mut map = lock.lock().unwrap();
        loop {
            if let Some(res) = map.get(&matrix_idx) {
                return res.clone();
            }
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                return Err(format!(
                    "prestage timed out after {}s for matrix {matrix_idx}",
                    PRESTAGE_WAIT_TIMEOUT.as_secs()
                ));
            };
            let (next_map, wait_res) = cv.wait_timeout(map, remaining).unwrap();
            map = next_map;
            if wait_res.timed_out() && !map.contains_key(&matrix_idx) {
                return Err(format!(
                    "prestage timed out after {}s for matrix {matrix_idx}",
                    PRESTAGE_WAIT_TIMEOUT.as_secs()
                ));
            }
        }
    }

    /// Start verifying the ticks of one escrow. Refuses a second registration of the same escrow
    /// (it would forget the ticks and the bill of the first) and a full table.
    fn register_tab(
        &self,
        verifier: TabTickVerifier,
        settled_tick: u32,
        address: Address,
    ) -> Result<(), String> {
        let tab = verifier.tab_id();
        let mut map = self.tab_verifiers.lock().unwrap();
        if map.range((tab, [0u8; 32])..=(tab, [0xFFu8; 32])).next().is_some() {
            return Err("escrow is already registered on this worker".into());
        }
        if map.len() >= MAX_TABS {
            return Err("tab_verifiers capacity exceeded".into());
        }
        map.insert(
            (tab, verifier.allowance_id()),
            TabAccount {
                verifier,
                settled_tick,
                address,
                answered_fee: 0,
                last_seq: 0,
            },
        );
        Ok(())
    }

    /// Whether this worker holds a verifier for escrow `tab`.
    fn tab_registered(&self, tab: &TabId) -> bool {
        self.tab_verifiers
            .lock()
            .unwrap()
            .range((*tab, [0u8; 32])..=(*tab, [0xFFu8; 32]))
            .next()
            .is_some()
    }

    /// Read the escrow at `tab` from the chain and register a verifier pinned to it.
    fn register_tab_from_chain(&self, tab: &TabId) -> Result<(), (&'static str, String)> {
        let Some(ref rpc_url) = self.rpc_url else {
            return Err(("400 Bad Request", "worker has no Solana RPC configured".into()));
        };
        let rpc = RpcChainClient::new(rpc_url)
            .map_err(|e| ("500 Internal Server Error", e.to_string()))?;
        let address = Address::new_from_array(*tab);
        let data = rpc
            .get_account_data(&address)
            .map_err(|e| ("502 Bad Gateway", e.to_string()))?
            .ok_or_else(|| ("404 Not Found", format!("no account at {address}")))?;
        self.register_tab_escrow(address, &data)
            .map_err(|e| ("400 Bad Request", e))
    }

    /// Register a verifier pinned to the `DRGTAB01` account bytes `data` at `tab`: the escrow
    /// must pay this worker for the model it serves.
    fn register_tab_escrow(&self, tab: Address, data: &[u8]) -> Result<(), String> {
        let session = PqTabWorker::from_escrow(self.program_id, tab, self.worker_kp.pubkey(), data)
            .map_err(|e| e.to_string())?;
        if session.escrow().model_id != self.model_id {
            return Err(format!(
                "escrow pays for model {} but this worker serves model {}",
                session.escrow().model_id,
                self.model_id
            ));
        }
        self.register_tab(*session.verifier(), session.escrow().settled_tick, tab)
    }

    /// Charge `fee` for query `seq` to escrow `tab` before running it. The worker serves an
    /// escrow only if it holds its verifier, only in increasing `seq`, only inside the deposit,
    /// and only inside the credit bound [`TAB_CREDIT_QUERIES`]. An all-zero `tab` is an unbilled
    /// query, which only a worker charging nothing serves.
    fn charge_tab(
        &self,
        tab: &TabId,
        seq: u64,
        fee: u64,
    ) -> Result<Option<TabCharge<'_>>, (&'static str, String)> {
        if *tab == [0u8; 32] {
            return if self.fee_per_prompt == 0 {
                Ok(None)
            } else {
                Err((
                    "402 Payment Required",
                    "this worker bills every query to a DRGTAB01 escrow".into(),
                ))
            };
        }
        let mut map = self.tab_verifiers.lock().unwrap();
        let Some((key, acct)) = map
            .range_mut((*tab, [0u8; 32])..=(*tab, [0xFFu8; 32]))
            .next()
        else {
            return Err((
                "404 Not Found",
                "no tick verifier is registered for this escrow".into(),
            ));
        };
        if seq <= acct.last_seq {
            return Err((
                "409 Conflict",
                format!("seq {seq} is not above the last answered seq {}", acct.last_seq),
            ));
        }
        let accrued = acct
            .verifier
            .accrued_payout()
            .map_err(|e| ("500 Internal Server Error", e.to_string()))?;
        let deposit = u64::from(acct.verifier.max_ticks()).saturating_mul(acct.verifier.unit_price());
        let billed = acct.answered_fee.saturating_add(fee);
        if billed > deposit {
            return Err((
                "402 Payment Required",
                format!("escrow deposit {deposit} cannot cover {billed} billed"),
            ));
        }
        if billed > accrued.saturating_add(TAB_CREDIT_QUERIES.saturating_mul(fee)) {
            return Err((
                "402 Payment Required",
                format!(
                    "answered_fee {} exceeds accrued_payout {accrued}: pay the outstanding answer first",
                    acct.answered_fee
                ),
            ));
        }
        let charge = TabCharge {
            state: self,
            key: *key,
            fee,
            seq,
            prev_seq: acct.last_seq,
            kept: false,
        };
        acct.answered_fee = billed;
        acct.last_seq = seq;
        Ok(Some(charge))
    }

    fn cache_defenses(&self, tab: [u8; 32], seq: u64, defenses: Vec<StreamWorkerDefense>) {
        let mut cache = self.packed_defense_cache.lock().unwrap();
        if cache.len() >= MAX_DEFENSE_CACHE_PER_TAB * 8 {
            if let Some(first_key) = cache.keys().next().copied() {
                cache.remove(&first_key);
            }
        }
        cache.insert((tab, seq), defenses);
    }

    #[allow(clippy::too_many_arguments)]
    fn execute_query(
        &self,
        matrix_idx: usize,
        tab: [u8; 32],
        seq: u64,
        req_fee: u64,
        min_slot: u64,
        m_rows: u32,
        query: &[u8],
        session_id: &str,
    ) -> Result<(SignedStreamReceipt, StreamResponse), (&'static str, String)> {
        let slot = self
            .matrix(matrix_idx)
            .map_err(|e| ("400 Bad Request", e))?;
        let fee = req_fee.max(self.fee_per_prompt);
        let Some(ref srv) = slot.stream else {
            return Err(("400 Bad Request", "StreamReinsPIRe disabled".into()));
        };
        let staged = self
            .sessions
            .lock()
            .unwrap()
            .get(session_id)
            .cloned()
            .ok_or_else(|| ("404 Not Found", "unknown session_id".into()))?;
        let lp = &srv.layer.public;
        let stream_query = stream_query_from_bytes(lp.layer, m_rows as usize, lp.k, query).ok_or((
            "400 Bad Request",
            "malformed stream query".to_string(),
        ))?;
        let charge = self.charge_tab(&tab, seq, fee)?;
        let prestaged = self
            .wait_prestaged(&staged, matrix_idx)
            .map_err(|e| ("400 Bad Request", e))?;
        self.prestaged_hits.fetch_add(1, Ordering::Relaxed);
        // `Y` stays unopened: the signed receipt commits the worker to its `y_root`.
        let (mut resp, scan) = srv
            .respond(&stream_query, &prestaged)
            .map_err(|e| ("400 Bad Request", e.to_string()))?;
        if let Some((row, col)) = self.cheat_cell {
            let idx = row * resp.n_cols + col;
            if idx < resp.b_star.len() {
                resp.b_star[idx] = (resp.b_star[idx] + 1) % Q_STREAM;
            }
        }
        let (receipt, defense) = produce_signed_stream_receipt_from_scan(
            tab,
            self.model_id,
            matrix_idx as u32,
            seq,
            min_slot,
            fee,
            &stream_query,
            &staged.uploads,
            &resp,
            &scan,
            &self.worker_sk,
            &self.receipt_pq,
        )
        .map_err(|e| ("400 Bad Request", e))?;
        self.cache_defenses(tab, seq, vec![defense]);
        if let Some(charge) = charge {
            charge.keep();
        }
        Ok((receipt, resp))
    }

    fn resolve_packed_block_cols(
        &self,
        matrix_idx: usize,
        packed_rows: usize,
        explicit_block_cols: usize,
    ) -> Result<usize, String> {
        let slot = self.matrix(matrix_idx)?;
        let k = slot.weights.k_cols as usize;
        if explicit_block_cols > 0 {
            if packed_rows
                .checked_mul(explicit_block_cols)
                .is_none_or(|v| v > self.stream_params.n)
            {
                return Err(format!(
                    "packed_rows ({packed_rows}) * block_cols ({explicit_block_cols}) exceeds ring_n {}",
                    self.stream_params.n
                ));
            }
            Ok(explicit_block_cols)
        } else {
            default_packed_block_cols(self.stream_params.n, k, packed_rows).ok_or_else(|| {
                format!(
                    "invalid packed_rows={packed_rows} for ring_n={} k={k}",
                    self.stream_params.n
                )
            })
        }
    }

    fn get_or_build_packed_server(
        &self,
        matrix_idx: usize,
        packed_rows: usize,
        block_cols: usize,
    ) -> Result<(Arc<PackedMatrixServer>, Arc<IntWeight>), String> {
        let slot = self.matrix(matrix_idx)?;
        let iw = slot
            .int_weight
            .as_ref()
            .cloned()
            .ok_or_else(|| format!("matrix {matrix_idx} has no IntWeight for packed stream"))?;
        let w_mat_root = slot
            .w_mat_root
            .ok_or_else(|| format!("matrix {matrix_idx} has no Dispute58 W root"))?;
        let key = (packed_rows, block_cols);
        if let Some(existing) = slot.packed.lock().unwrap().get(&key).cloned() {
            return Ok((existing, iw));
        }
        let (layer, _mask_pub) = PackedStreamServerLayer::setup(
            &self.stream_params,
            &STREAM_CRS,
            matrix_idx as u64,
            &iw,
            packed_rows,
            block_cols,
        )
        .map_err(|e| format!("PackedStreamServerLayer::setup(m={matrix_idx}): {e:?}"))?;
        let h_mat_roots_per_row = packed_h_matrix_roots_ntt(
            &self.stream_params,
            &STREAM_CRS,
            matrix_idx as u64,
            &iw,
            packed_rows,
            block_cols,
        )
        .map_err(|e| format!("packed_h_matrix_roots_ntt(m={matrix_idx}): {e:?}"))?;
        let case_a_len = (self.stream_params.ell * self.stream_params.n) as u32;
        let built = Arc::new(PackedMatrixServer {
            layer,
            w_mat_root,
            h_mat_roots_per_row,
            case_a_len,
        });
        let mut map = slot.packed.lock().unwrap();
        let entry = map.entry(key).or_insert_with(|| Arc::clone(&built));
        Ok((Arc::clone(entry), iw))
    }

    fn trigger_wavefront_packed_prestage(
        self: &Arc<Self>,
        session: &Arc<StagedPackedSession>,
        start_matrix: usize,
    ) {
        let mut indices = Vec::new();
        {
            let mut started = session.started.lock().unwrap();
            for m_idx in start_matrix..self.matrices.len() {
                if started.insert(m_idx) && self.matrices[m_idx].int_weight.is_some() {
                    indices.push(m_idx);
                }
            }
        }
        if indices.is_empty() {
            return;
        }
        let st = Arc::clone(self);
        let sess = Arc::clone(session);
        let run_work = move || {
            for m_idx in indices {
                let res = (|| -> Result<Arc<PackedPrestagedMask>, String> {
                    let bc = st.resolve_packed_block_cols(
                        m_idx,
                        sess.packed_rows,
                        sess.explicit_block_cols,
                    )?;
                    let (psrv, iw) = st.get_or_build_packed_server(m_idx, sess.packed_rows, bc)?;
                    let pre = psrv
                        .layer
                        .prestage_mask(&iw, &sess.upload)
                        .map_err(|e| format!("PackedStreamServerLayer::prestage_mask: {e:?}"))?;
                    Ok(Arc::new(pre))
                })();
                let (lock, cv) = &*sess.prestaged;
                let mut map = lock.lock().unwrap();
                map.insert(m_idx, res);
                cv.notify_all();
            }
        };
        if let Some(slot) = ThreadSlot::try_acquire(&ACTIVE_PRESTAGE_THREADS, MAX_PRESTAGE_THREADS) {
            thread::spawn(move || {
                let _slot = slot;
                run_work();
            });
        } else {
            run_work();
        }
    }

    fn stage_packed_session_ksk(
        self: &Arc<Self>,
        session_id: String,
        packed_rows: usize,
        explicit_block_cols: usize,
        upload: KskUpload,
        matrix_idx: usize,
    ) {
        let staged = Arc::new(StagedPackedSession {
            packed_rows,
            explicit_block_cols,
            upload,
            prestaged: Arc::new((Mutex::new(BTreeMap::new()), Condvar::new())),
            started: Mutex::new(BTreeSet::new()),
        });
        {
            let mut sessions = self.packed_sessions.lock().unwrap();
            if sessions.len() >= MAX_SESSIONS && !sessions.contains_key(&session_id) {
                if let Some(oldest) = sessions.keys().next().cloned() {
                    sessions.remove(&oldest);
                }
            }
            sessions.insert(session_id, Arc::clone(&staged));
        }
        self.trigger_wavefront_packed_prestage(
            &staged,
            matrix_idx.min(self.matrices.len().saturating_sub(1)),
        );
    }

    fn wait_packed_prestaged(
        self: &Arc<Self>,
        session: &Arc<StagedPackedSession>,
        matrix_idx: usize,
    ) -> Result<Arc<PackedPrestagedMask>, String> {
        self.trigger_wavefront_packed_prestage(session, matrix_idx);
        let deadline = Instant::now() + PRESTAGE_WAIT_TIMEOUT;
        let (lock, cv) = &*session.prestaged;
        let mut map = lock.lock().unwrap();
        loop {
            if let Some(res) = map.get(&matrix_idx) {
                return res.clone();
            }
            let Some(remaining) = deadline.checked_duration_since(Instant::now()) else {
                return Err(format!(
                    "packed prestage timed out after {}s for matrix {matrix_idx}",
                    PRESTAGE_WAIT_TIMEOUT.as_secs()
                ));
            };
            let (next_map, wait_res) = cv.wait_timeout(map, remaining).unwrap();
            map = next_map;
            if wait_res.timed_out() && !map.contains_key(&matrix_idx) {
                return Err(format!(
                    "packed prestage timed out after {}s for matrix {matrix_idx}",
                    PRESTAGE_WAIT_TIMEOUT.as_secs()
                ));
            }
        }
    }

    fn execute_packed_query(
        self: &Arc<Self>,
        matrix_idx: usize,
        req: QueryPackedCompactBinReq,
    ) -> Result<QueryPackedCompactBinResp, String> {
        if req.query.ring_n != self.stream_params.n {
            return Err(format!(
                "packed query ring_n {} != server ring_n {}",
                req.query.ring_n, self.stream_params.n
            ));
        }
        let staged = self
            .packed_sessions
            .lock()
            .unwrap()
            .get(&req.session_id)
            .cloned()
            .ok_or_else(|| "unknown packed session_id".to_string())?;
        if staged.packed_rows != req.query.packed_rows {
            return Err(format!(
                "packed query rows {} != staged packed_rows {}",
                req.query.packed_rows, staged.packed_rows
            ));
        }
        let expected_bc =
            self.resolve_packed_block_cols(matrix_idx, staged.packed_rows, staged.explicit_block_cols)?;
        let (psrv, iw) = self.get_or_build_packed_server(
            matrix_idx,
            req.query.packed_rows,
            req.query.block_cols,
        )?;
        let pre = if req.query.block_cols == expected_bc {
            let p = self.wait_packed_prestaged(&staged, matrix_idx)?;
            self.prestaged_hits.fetch_add(1, Ordering::Relaxed);
            p
        } else {
            Arc::new(
                psrv.layer
                    .prestage_mask(&iw, &staged.upload)
                    .map_err(|e| format!("packed on-demand prestage failed: {e:?}"))?,
            )
        };

        let query_root = req
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical packed query residues".to_string())?;
        let ksk_root = ksk_upload_dispute58_root(std::slice::from_ref(&staged.upload))
            .ok_or_else(|| "non-canonical packed KSK residues".to_string())?;

        if req.fee < self.fee_per_prompt {
            return Err(format!(
                "packed query fee {} below worker minimum {}",
                req.fee, self.fee_per_prompt
            ));
        }

        if let Some(ref auth) = req.qauth {
            if !auth.verify() {
                return Err("invalid Ed448 WorkerQueryAuth signature".into());
            }
            if auth.channel != req.tab
                || auth.seq != req.seq
                || auth.query_root != query_root
                || auth.ksk_root != ksk_root
                || auth.min_slot != req.min_slot
                || auth.fee != req.fee
            {
                return Err("WorkerQueryAuth metadata mismatch against packed query".into());
            }
        }

        let charge = self
            .charge_tab(&req.tab, req.seq, req.fee)
            .map_err(|(_, msg)| msg)?;
        let (mut resp, scan) = psrv
            .layer
            .apply_prestaged_scan(&iw, &req.query, &pre)
            .ok_or_else(|| "PackedStreamServerLayer refused query".to_string())?;
        let mut y_row_major = scan.y().to_vec();

        // Apply configured adversarial cheat (explicit PackedCheatMode or WorkerServerConfig::cheat_cell).
        let active_cheat = *self.packed_cheat.lock().unwrap();
        match active_cheat {
            PackedCheatMode::CorruptBStar {
                matrix_idx: target_m,
                row,
                col,
                delta,
            } => {
                if target_m.is_none_or(|m| m == matrix_idx) {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        resp.b_star[idx] = (resp.b_star[idx] + (delta % Q_STREAM)) % Q_STREAM;
                    }
                }
            }
            PackedCheatMode::CorruptYAndBStar {
                matrix_idx: target_m,
                row,
                col,
                delta,
            } => {
                if target_m.is_none_or(|m| m == matrix_idx) {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        let d = delta % Q_STREAM;
                        y_row_major[idx] = (y_row_major[idx] + d) % Q_STREAM;
                        resp.b_star[idx] = (resp.b_star[idx] + d) % Q_STREAM;
                    }
                }
            }
            PackedCheatMode::Honest => {}
            PackedCheatMode::None => {
                if let Some((row, col)) = self.cheat_cell {
                    let idx = row * resp.n_cols + col;
                    if idx < resp.b_star.len() {
                        resp.b_star[idx] = (resp.b_star[idx] + 1) % Q_STREAM;
                    }
                }
            }
        }

        let y_batch_root = build_y58_tree(&y_row_major)
            .ok_or_else(|| "non-canonical packed Y residues".to_string())?
            .root();
        let b_batch_root = resp
            .dispute58_b_star_root()
            .ok_or_else(|| "non-canonical packed b* residues".to_string())?;
        resp.y_root = y_batch_root;

        let fee = req.fee;
        let (ed448_bundle, receipt_digest) = match self.ed448_signer.as_ref() {
            Some(signer_mtx) => {
                let mut signer = signer_mtx.lock().unwrap();
                let rc_unsigned = WorkerStreamReceipt {
                    channel: req.tab,
                    worker: signer.verifying_key(),
                    model_id: self.model_id,
                    matrix_idx: matrix_idx as u32,
                    m_rows: req.query.packed_rows as u32,
                    seq: req.seq,
                    issued_slot: req.min_slot,
                    query_root,
                    ksk_root,
                    y_root: y_batch_root,
                    b_star_root: b_batch_root,
                    fee,
                    signature: Ed448Signature([0u8; ED448_SIGNATURE_LEN]),
                    pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
                };
                let (signed_rc, commit_sig) = signer
                    .sign_receipt_and_commitment(rc_unsigned)
                    .map_err(|e| format!("WorkerEd448Signer refused packed receipt: {e}"))?;
                let dig = signed_rc.digest();
                let bundle = PackedEd448ReceiptBundle {
                    receipt: signed_rc,
                    commitment_sig: commit_sig.0,
                    epoch: signer.epoch(),
                    pq_root: signer.pq_root(),
                };
                (Some(bundle), dig)
            }
            None => {
                let dig = sha256(&[
                    b"DRGPACK/RCPT/v1",
                    &req.tab,
                    &req.seq.to_le_bytes(),
                    &y_batch_root,
                    &b_batch_root,
                ]);
                (None, dig)
            }
        };

        let (per_row_y_roots, per_row_d58_open_sigs) = if req.court_id != [0u8; 32] {
            let court_addr = Address::new_from_array(req.court_id);
            let (y_roots, open_sigs, defenses) = produce_packed_row_d58_sigs_and_defenses(
                &court_addr,
                ScaleMode::ColMaxNorm7Int,
                0,
                &receipt_digest,
                &psrv.w_mat_root,
                &psrv.h_mat_roots_per_row,
                psrv.case_a_len,
                &req.query,
                &staged.upload,
                &resp,
                &y_row_major,
                &self.worker_sk,
            )?;
            self.cache_defenses(req.tab, req.seq, defenses);
            (y_roots, open_sigs)
        } else {
            (Vec::new(), Vec::new())
        };

        if let Some(charge) = charge {
            charge.keep();
        }
        self.packed_queries_served.fetch_add(1, Ordering::Relaxed);
        Ok(QueryPackedCompactBinResp {
            resp,
            ed448_bundle,
            per_row_y_roots,
            per_row_d58_open_sigs,
        })
    }

    /// Verify one `DTIK0001` frame against the verifier of its escrow. The reply reports the
    /// escrow's highest verified tick and total payout as the escrow numbers them.
    fn verify_tab_tick_wire(&self, wire: &[u8]) -> Result<PayTabTickBinResp, String> {
        let tick = decode_pay_tab_tick_req(wire).map_err(|e| e.to_string())?;
        let mut map = self.tab_verifiers.lock().unwrap();
        let acct = map
            .get_mut(&(tick.tab_id, tick.allowance_id))
            .ok_or_else(|| "unknown (tab_id, allowance_id) PayWord verifier".to_string())?;
        let local = local_tick(&tick, acct.settled_tick)
            .map_err(|e| format!("TabTickVerifier rejected tick: {e}"))?;
        let delta = acct
            .verifier
            .verify_tick(&local)
            .map_err(|e| format!("TabTickVerifier rejected tick: {e}"))?;
        let reply = PayTabTickBinResp {
            delta_ticks: delta,
            highest_tick: acct.highest_tick(),
            accrued_payout: acct.total_payout(),
        };
        drop(map);
        self.total_tab_ticks_verified
            .fetch_add(u64::from(delta), Ordering::Relaxed);
        Ok(reply)
    }
}

pub struct WorkerHttpServer {
    addr: SocketAddr,
    stop: Arc<AtomicBool>,
    handle: Option<JoinHandle<()>>,
    state: Arc<WorkerState>,
}

impl WorkerHttpServer {
    pub fn start(bind_addr: &str, cfg: WorkerServerConfig) -> Result<Self, NodeError> {
        let seed: [u8; 32] = cfg.worker_keypair.to_bytes()[..32].try_into().unwrap();
        let receipt_pq = match cfg.ed448_signer.as_ref() {
            Some(edcfg) => crate::receipt_pq::ReceiptPqKey::from_ed448(&edcfg.signing_key),
            None => crate::receipt_pq::ReceiptPqKey::from_ed25519(&SigningKey::from_bytes(&seed)),
        };
        let ed448_signer = match cfg.ed448_signer {
            Some(edcfg) => Some(Mutex::new(
                WorkerEd448Signer::open_persistent(
                    edcfg.signing_key,
                    edcfg.epoch,
                    edcfg.pq_root,
                    &edcfg.journal_path,
                    edcfg.max_entries,
                )
                .map_err(|e| NodeError::Io(std::io::Error::other(e)))?,
            )),
            None => None,
        };
        let seed: [u8; 32] = cfg.worker_keypair.to_bytes()[..32].try_into().unwrap();
        let worker_sk = SigningKey::from_bytes(&seed);
        let stream_params = cfg
            .stream_params_override
            .unwrap_or_else(|| cfg.security.stream_profile().params());

        let mut all_workers = Vec::with_capacity(1 + cfg.extra_matrices.len());
        all_workers.push(cfg.weights);
        all_workers.extend(cfg.extra_matrices);

        let mut matrices = Vec::with_capacity(all_workers.len());
        let mut manifest_entries = Vec::with_capacity(all_workers.len());
        for (idx, w) in all_workers.into_iter().enumerate() {
            let weight_root = w.weight_root()?;
            manifest_entries.push(ManifestEntry {
                matrix_idx: idx as u32,
                dim_k: w.k_cols,
                dim_n: w.n_cols,
                matrix_ptq1_root: weight_root,
            });
            let int_weight = w.to_int_weight(&format!("ptq1-layer-{idx}")).ok().map(Arc::new);
            let w_mat_root = build_w_mat_tree_from_ptq1_tiles(
                w.weight_tiles(),
                w.k_cols as usize,
                w.n_cols as usize,
                true,
            )
            .map(|(t, _, _)| t.root());
            let stream = StreamReinsPireServer::setup(
                &stream_params,
                &STREAM_CRS,
                idx as u64,
                &w,
                w.m_rows.max(1) as usize,
            )
            .ok()
            .map(Arc::new);
            matrices.push(MatrixSlot {
                weights: w,
                stream,
                int_weight,
                w_mat_root,
                packed: Mutex::new(BTreeMap::new()),
            });
        }
        let mroot = manifest_root(sha256, &manifest_entries)
            .ok_or_else(|| NodeError::Serialization("invalid ModelManifest entries".into()))?;

        let state = Arc::new(WorkerState {
            program_id: cfg.program_id,
            model_id: cfg.model_id,
            worker_kp: cfg.worker_keypair,
            receipt_pq,
            worker_sk,
            stream_params,
            matrices,
            manifest_root: mroot,
            security: cfg.security,
            fee_per_prompt: cfg.fee_per_prompt,
            rpc_url: cfg.rpc_url,
            cheat_cell: cfg.cheat_cell,
            packed_cheat: Mutex::new(PackedCheatMode::None),
            sessions: Mutex::new(BTreeMap::new()),
            packed_sessions: Mutex::new(BTreeMap::new()),
            packed_defense_cache: Mutex::new(BTreeMap::new()),
            tab_verifiers: Mutex::new(BTreeMap::new()),
            anon_pools: Mutex::new(BTreeMap::new()),
            prestaged_hits: AtomicU64::new(0),
            packed_queries_served: AtomicU64::new(0),
            total_tab_ticks_verified: AtomicU64::new(0),
            ed448_signer,
        });
        let listener = TcpListener::bind(bind_addr)?;
        listener.set_nonblocking(true)?;
        let addr = listener.local_addr()?;
        let stop = Arc::new(AtomicBool::new(false));
        let stop_flag = Arc::clone(&stop);
        let st = Arc::clone(&state);

        let handle = thread::spawn(move || {
            let pool_state = Arc::clone(&st);
            let pool: ConnPool<(TcpStream, Permit)> =
                ConnPool::new(WORKER_POOL_THREADS, move |(stream, _permit)| {
                    serve_worker_connection(&pool_state, stream);
                });
            let slots = &crate::connections::HTTP_REQUESTS;
            while !stop_flag.load(Ordering::Relaxed) {
                match listener.accept() {
                    Ok((stream, peer)) => {
                        let Some(permit) = slots.acquire(peer.ip(), &stream) else {
                            continue;
                        };
                        pool.submit((stream, permit));
                    }
                    Err(ref e) if e.kind() == std::io::ErrorKind::WouldBlock => {
                        thread::sleep(Duration::from_millis(5));
                    }
                    Err(_) => break,
                }
            }
            pool.shutdown();
        });

        Ok(Self {
            addr,
            stop,
            handle: Some(handle),
            state,
        })
    }

    pub fn local_addr(&self) -> SocketAddr {
        self.addr
    }

    pub fn base_url(&self) -> String {
        format!("http://{}", self.addr)
    }

    pub fn manifest_root(&self) -> [u8; 32] {
        self.state.manifest_root
    }

    pub fn prestaged_hits(&self) -> u64 {
        self.state.prestaged_hits.load(Ordering::Relaxed)
    }

    pub fn packed_queries_served(&self) -> u64 {
        self.state.packed_queries_served.load(Ordering::Relaxed)
    }

    pub fn total_tab_ticks_verified(&self) -> u64 {
        self.state.total_tab_ticks_verified.load(Ordering::Relaxed)
    }

    pub fn worker_ed25519_pubkey(&self) -> [u8; 32] {
        self.state.worker_sk.verifying_key().to_bytes()
    }

    /// Eagerly pre-setup `PackedStreamServerLayer` and per-row `Dispute58` `H'_W` roots across
    /// all hosted matrices in parallel for `packed_rows`-way negacyclic ring-slot packing.
    pub fn prepare_packed_layers(&self, packed_rows: usize) -> Result<(), NodeError> {
        let st = Arc::clone(&self.state);
        let n = st.matrices.len();
        let res: Result<Vec<()>, String> = (0..n)
            .into_par_iter()
            .map(|m_idx| {
                let bc = st.resolve_packed_block_cols(m_idx, packed_rows, 0)?;
                let _ = st.get_or_build_packed_server(m_idx, packed_rows, bc)?;
                Ok(())
            })
            .collect();
        res.map(|_| ()).map_err(NodeError::Serialization)
    }

    /// Register a post-quantum `PayWord` [`TabTickVerifier`] on this worker server so incoming
    /// `OP_PAY_TAB_TICK` (`108 B` `DTIK0001`) frames are verified in `~114 ns` and queries billed
    /// to its escrow are served. The verifier's chain starts at the escrow's `pay_root`, and the
    /// escrow account is taken to be at the verifier's `tab_id`.
    pub fn register_tab_verifier(&self, verifier: TabTickVerifier) -> Result<(), NodeError> {
        let address = Address::new_from_array(verifier.tab_id());
        self.state.register_tab(verifier, 0, address).map_err(NodeError::Http)
    }

    /// Register a verifier pinned to the `DRGTAB01` escrow account bytes `account_data` at `tab`.
    pub fn register_tab_escrow(&self, tab: Address, account_data: &[u8]) -> Result<(), NodeError> {
        self.state
            .register_tab_escrow(tab, account_data)
            .map_err(NodeError::Http)
    }

    /// Snapshot the highest verified [`TabTickVoucher`] for `(tab_id, allowance_id)`, numbered as
    /// the escrow numbers its ticks.
    pub fn tab_verifier_voucher(
        &self,
        tab_id: &TabId,
        allowance_id: &AllowanceId,
    ) -> Option<TabTickVoucher> {
        self.state
            .tab_verifiers
            .lock()
            .unwrap()
            .get(&(*tab_id, *allowance_id))
            .map(|a| absolute_voucher(&a.verifier, a.settled_tick))
    }

    /// Current `(highest_tick, accrued_payout)` for `(tab_id, allowance_id)`.
    pub fn tab_verifier_stats(
        &self,
        tab_id: &TabId,
        allowance_id: &AllowanceId,
    ) -> Option<(u32, u64)> {
        let map = self.state.tab_verifiers.lock().unwrap();
        let a = map.get(&(*tab_id, *allowance_id))?;
        Some((a.highest_tick(), a.total_payout()))
    }

    /// Fees of every query this worker answered on `(tab_id, allowance_id)` since it registered
    /// the escrow.
    pub fn tab_answered_fee(&self, tab_id: &TabId, allowance_id: &AllowanceId) -> Option<u64> {
        let map = self.state.tab_verifiers.lock().unwrap();
        map.get(&(*tab_id, *allowance_id)).map(|a| a.answered_fee)
    }

    /// Configure adversarial fault injection for packed multi-row `OP_QUERY_PACKED_COMPACT` calls.
    pub fn set_packed_cheat_mode(&self, mode: PackedCheatMode) {
        *self.state.packed_cheat.lock().unwrap() = mode;
    }

    /// Retrieve cached per-row [`StreamWorkerDefense`] bundles retained for `(tab, seq)` so
    /// an interactive `Dispute58` court test can exercise worker defense & single-step conviction.
    pub fn packed_defenses(&self, tab: &[u8; 32], seq: u64) -> Option<Vec<StreamWorkerDefense>> {
        self.state
            .packed_defense_cache
            .lock()
            .unwrap()
            .get(&(*tab, seq))
            .cloned()
    }

    pub fn stream_server(&self) -> Option<&StreamReinsPireServer> {
        self.state.matrices[0].stream.as_deref()
    }

    /// Returns the Ed448 verifying key if this worker was started with a persistent Ed448 signer.
    pub fn ed448_verifying_key(&self) -> Option<Ed448VerifyingKey> {
        self.state
            .ed448_signer
            .as_ref()
            .map(|s| s.lock().unwrap().verifying_key())
    }

    /// Sign (or return the idempotently cached) `CorruptStreamColumn` commitment via the worker's
    /// crash-persistent [`WorkerEd448Signer`].
    pub fn sign_ed448_commitment(
        &self,
        receipt: &WorkerStreamReceipt,
    ) -> Result<Ed448Signature, WorkerSignerError> {
        let signer = self
            .state
            .ed448_signer
            .as_ref()
            .ok_or(WorkerSignerError::SignerNotConfigured)?;
        signer.lock().unwrap().sign_commitment(receipt)
    }

    /// Start the worker HTTP server and register a `DRGPOOL2` anonymous Merkle pool in one call.
    pub fn start_with_anon_pool(
        bind_addr: &str,
        cfg: WorkerServerConfig,
        policy: AnonPoolPolicyConfig,
    ) -> Result<Self, NodeError> {
        let srv = Self::start(bind_addr, cfg)?;
        srv.register_anon_pool(policy)?;
        Ok(srv)
    }

    /// Register a `DRGPOOL2` anonymous Merkle pool hosted on `/v1/pool/{deposit,merkle-proof,open-tab}`.
    pub fn register_anon_pool(&self, policy: AnonPoolPolicyConfig) -> Result<Address, NodeError> {
        let pool_id = policy.pool_id;
        let ledger = AnonPoolLedger::new(
            self.state.program_id,
            self.state.worker_kp.pubkey(),
            self.state.model_id,
            self.state.worker_kp.pubkey(),
            policy,
        )
        .map_err(|e| NodeError::Serialization(format!("invalid anon pool config: {e:?}")))?;
        let (pda, _) = anon_pool_pda(&self.state.program_id, &pool_id);
        self.state
            .anon_pools
            .lock()
            .unwrap()
            .insert(pool_id, Arc::new(Mutex::new(ledger)));
        Ok(pda)
    }

    pub fn anon_pool_state(&self, pool_id: &[u8; 32]) -> Option<AnonPoolState<Box<[u8]>>> {
        let ledger = self.state.anon_pools.lock().unwrap().get(pool_id).cloned()?;
        let guard = ledger.lock().unwrap();
        Some(guard.state().clone())
    }

    pub fn anon_pool_nullifier(
        &self,
        pool_id: &[u8; 32],
        nullifier: &[u8; 32],
    ) -> Option<PoolNullifierRecord> {
        let ledger = self.state.anon_pools.lock().unwrap().get(pool_id).cloned()?;
        let guard = ledger.lock().unwrap();
        guard.nullifier_record(nullifier).copied()
    }

    pub fn shutdown(&mut self) {
        self.stop.store(true, Ordering::Relaxed);
        if let Some(h) = self.handle.take() {
            let _ = h.join();
        }
    }
}

impl Drop for WorkerHttpServer {
    fn drop(&mut self) {
        self.shutdown();
    }
}

fn serve_worker_connection(state: &Arc<WorkerState>, mut stream: TcpStream) {
    let _ = stream.set_nonblocking(false);
    let _ = stream.set_nodelay(true);
    let _ = stream.set_read_timeout(Some(Duration::from_secs(240)));
    let _ = stream.set_write_timeout(Some(Duration::from_secs(240)));

    // Peek first 8 bytes: raw persistent DRGBIN01 binary stream vs HTTP/1.1 Keep-Alive.
    let mut magic = [0u8; 8];
    let n = match stream.peek(&mut magic) {
        Ok(n) if n > 0 => n,
        _ => return,
    };
    if n >= 8 && magic == DRGBIN_MAGIC {
        let mut discard = [0u8; 8];
        if stream.read_exact(&mut discard).is_err() {
            return;
        }
        let Ok(writer_stream) = stream.try_clone() else {
            return;
        };
        let mut reader = BufReader::new(stream);
        let mut writer = writer_stream;
        while let Ok(Some(frame)) = DrgBinFrame::read_from(&mut reader) {
            let resp = handle_worker_bin_frame(state, frame);
            if resp.write_to(&mut writer).is_err() {
                break;
            }
        }
        return;
    }

    // Persistent HTTP/1.1 Keep-Alive loop over one single BufReader.
    let Ok(mut writer) = stream.try_clone() else {
        return;
    };
    let mut reader = BufReader::new(stream);
    while let Ok(Some(req)) = read_http_request_keepalive(&mut reader) {
        let (status, ctype, resp_bytes) =
            handle_worker_http_req(state, &req.method, &req.path, &req.content_type, &req.body);
        if write_http_response(&mut writer, status, ctype, &resp_bytes, req.keep_alive).is_err() {
            break;
        }
        if !req.keep_alive {
            break;
        }
    }
}

fn handle_worker_bin_frame(state: &Arc<WorkerState>, frame: DrgBinFrame) -> DrgBinFrame {
    let sid = frame.stream_id;
    let m_idx = usize::from(frame.matrix_idx);
    match frame.op {
        OP_INFO => {
            let info = build_worker_info(state);
            DrgBinFrame::response(sid, OP_INFO, 0, frame.matrix_idx, serde_json::to_vec(&info).unwrap())
        }
        OP_STREAM_PARAMS => match state.matrix(m_idx).ok().and_then(|s| s.stream.as_ref()) {
            Some(srv) => {
                let wire = StreamParamsWire::from_server(state.security, srv);
                DrgBinFrame::response(
                    sid,
                    OP_STREAM_PARAMS,
                    0,
                    frame.matrix_idx,
                    serde_json::to_vec(&wire).unwrap(),
                )
            }
            None => DrgBinFrame::error(sid, "StreamReinsPIRe not enabled for matrix_idx"),
        },
        OP_STAGE_KSK => match StageKskBin::decode(&frame.payload) {
            Ok(staged) => {
                state.stage_session_ksk(staged.session_id, staged.uploads, m_idx);
                DrgBinFrame::response(sid, OP_STAGE_KSK, 0, frame.matrix_idx, vec![1])
            }
            Err(e) => DrgBinFrame::error(sid, e.to_string()),
        },
        OP_QUERY_COMPACT => {
            let req = match QueryBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            let Some(session_id) = req.session_id.as_deref() else {
                return DrgBinFrame::error(sid, "stream query requires session_id");
            };
            match state.execute_query(
                m_idx,
                req.tab,
                req.seq,
                req.fee,
                req.min_slot,
                req.m_rows,
                &req.query,
                session_id,
            ) {
                Ok((receipt, resp)) => {
                    let payload = QueryCompactBinResp::encode(&receipt, &resp);
                    let mut flags = FLAG_COMPACT_BSTAR_ONLY;
                    if state.matrices.len() > 1 {
                        flags |= FLAG_MANIFEST_MATRIX;
                    }
                    DrgBinFrame::response(sid, OP_QUERY_COMPACT, flags, frame.matrix_idx, payload)
                }
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_CLAIM_TAB => {
            let req: TabClaimRequest = match serde_json::from_slice(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match handle_tab_claim(state, req) {
                Ok(rep) => DrgBinFrame::response(
                    sid,
                    OP_CLAIM_TAB,
                    0,
                    frame.matrix_idx,
                    serde_json::to_vec(&rep).unwrap(),
                ),
                Err((_, msg)) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_STAGE_PACKED_KSK => match StagePackedKskBin::decode(&frame.payload) {
            Ok(staged) => {
                state.stage_packed_session_ksk(
                    staged.session_id,
                    staged.packed_rows as usize,
                    staged.block_cols as usize,
                    staged.upload,
                    m_idx,
                );
                DrgBinFrame::response(
                    sid,
                    OP_STAGE_PACKED_KSK,
                    FLAG_PACKED_MULTI_ROW,
                    frame.matrix_idx,
                    vec![1],
                )
            }
            Err(e) => DrgBinFrame::error(sid, e.to_string()),
        },
        OP_QUERY_PACKED_COMPACT => {
            let req = match QueryPackedCompactBinReq::decode(&frame.payload) {
                Ok(r) => r,
                Err(e) => return DrgBinFrame::error(sid, e.to_string()),
            };
            match state.execute_packed_query(m_idx, req) {
                Ok(reply) => {
                    let mut flags = FLAG_COMPACT_BSTAR_ONLY | FLAG_PACKED_MULTI_ROW;
                    if state.matrices.len() > 1 {
                        flags |= FLAG_MANIFEST_MATRIX;
                    }
                    if reply.ed448_bundle.is_some() {
                        flags |= FLAG_HAS_ED448_RECEIPT;
                    }
                    if !reply.per_row_d58_open_sigs.is_empty() {
                        flags |= FLAG_HAS_D58_OPEN_SIGS;
                    }
                    match reply.encode() {
                        Ok(payload) => DrgBinFrame::response(
                            sid,
                            OP_QUERY_PACKED_COMPACT,
                            flags,
                            frame.matrix_idx,
                            payload,
                        ),
                        Err(e) => DrgBinFrame::error(sid, e.to_string()),
                    }
                }
                Err(msg) => DrgBinFrame::error(sid, msg),
            }
        }
        OP_PAY_TAB_TICK => match state.verify_tab_tick_wire(&frame.payload) {
            Ok(ack) => DrgBinFrame::response(
                sid,
                OP_PAY_TAB_TICK,
                0,
                frame.matrix_idx,
                ack.encode().to_vec(),
            ),
            Err(msg) => DrgBinFrame::error(sid, msg),
        },
        other => DrgBinFrame::error(sid, format!("unknown DRGBIN01 opcode {other}")),
    }
}

fn build_worker_info(state: &WorkerState) -> WorkerInfoResponse {
    let m0 = &state.matrices[0];
    WorkerInfoResponse {
        status: "ok".into(),
        worker_pubkey: state.worker_kp.pubkey().to_string(),
        program_id: state.program_id.to_string(),
        model_id: state.model_id,
        dim_k: m0.weights.k_cols,
        dim_n: m0.weights.n_cols,
        num_layers: state.matrices.len() as u32,
        weight_root_hex: hex_encode(&state.manifest_root),
        security_tier: state.security.name().into(),
        fee_per_prompt: state.fee_per_prompt,
        stream_enabled: m0.stream.is_some(),
        drgbin_enabled: true,
        prestaged_hits: state.prestaged_hits.load(Ordering::Relaxed),
        ed448_pubkey_hex: state
            .ed448_signer
            .as_ref()
            .map(|s| hex_encode(s.lock().unwrap().verifying_key().as_bytes())),
    }
}

/// Land the worker's highest verified voucher of one escrow on chain.
fn handle_tab_claim(
    state: &WorkerState,
    req: TabClaimRequest,
) -> Result<TabClaimResponse, (&'static str, String)> {
    let Some(ref rpc_url) = state.rpc_url else {
        return Err(("400 Bad Request", "worker has no Solana RPC configured".into()));
    };
    let tab = hex_decode_fixed::<32>(&req.tab_hex).map_err(|e| ("400 Bad Request", e))?;
    let (address, voucher) = state
        .tab_verifiers
        .lock()
        .unwrap()
        .range((tab, [0u8; 32])..=(tab, [0xFFu8; 32]))
        .next()
        .map(|(_, a)| (a.address, absolute_voucher(&a.verifier, a.settled_tick)))
        .ok_or_else(|| ("404 Not Found", "no tick verifier is registered for this escrow".into()))?;
    let mut rpc = RpcChainClient::new(rpc_url).map_err(|e| ("500 Internal Server Error", e.to_string()))?;
    submit_tab_claim(
        &mut rpc,
        &state.program_id,
        &state.worker_kp,
        &address,
        &voucher,
    )
    .map_err(|e| {
        eprintln!("[worker] /v1/tab/claim error: {e}");
        ("500 Internal Server Error", e.to_string())
    })
}

/// Register the escrow named by a `POST /v1/tab/register` body, reading it from the chain.
fn handle_tab_register(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: TabRegisterRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let tab = match hex_decode_fixed::<32>(&req.tab_hex) {
        Ok(t) => t,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if !state.tab_registered(&tab) {
        if let Err((status, msg)) = state.register_tab_from_chain(&tab) {
            return (status, err_json(msg));
        }
    }
    let map = state.tab_verifiers.lock().unwrap();
    match map.range((tab, [0u8; 32])..=(tab, [0xFFu8; 32])).next() {
        Some((_, a)) => (
            "200 OK",
            serde_json::to_vec(&TabTickResponse {
                delta_ticks: 0,
                highest_tick: a.highest_tick(),
                accrued_payout: a.total_payout(),
            })
            .unwrap(),
        ),
        None => ("404 Not Found", err_json("escrow is not registered")),
    }
}

fn ureq_err_msg(e: ureq::Error) -> String {
    match e {
        ureq::Error::Status(code, resp) => {
            let body = resp.into_string().unwrap_or_default();
            format!("HTTP {code}: {body}")
        }
        other => other.to_string(),
    }
}

fn err_json(msg: impl std::fmt::Display) -> Vec<u8> {
    serde_json::to_vec(&serde_json::json!({ "error": msg.to_string() }))
        .unwrap_or_else(|_| b"{}".to_vec())
}

fn handle_worker_http_req(
    state: &Arc<WorkerState>,
    method: &str,
    path: &str,
    _content_type: &str,
    body: &[u8],
) -> (&'static str, &'static str, Vec<u8>) {
    if method == "POST" && path == "/bin" {
        return match DrgBinFrame::decode_http_body(body) {
            Ok(frame) => {
                let resp = handle_worker_bin_frame(state, frame);
                let status = if resp.op == OP_ERROR {
                    "400 Bad Request"
                } else {
                    "200 OK"
                };
                (status, "application/octet-stream", resp.encode_http_body())
            }
            Err(e) => (
                "400 Bad Request",
                "application/octet-stream",
                DrgBinFrame::error(0, e.to_string()).encode_http_body(),
            ),
        };
    }
    let (status, resp) = handle_worker_json_req(state, method, path, body);
    (status, "application/json", resp)
}

fn handle_worker_json_req(
    state: &WorkerState,
    method: &str,
    path: &str,
    body: &[u8],
) -> (&'static str, Vec<u8>) {
    let (base_path, query_str) = path.split_once('?').unwrap_or((path, ""));
    let query_matrix_idx: usize = query_str
        .split('&')
        .find_map(|kv| kv.strip_prefix("matrix_idx="))
        .and_then(|v| v.parse().ok())
        .unwrap_or(0);
    match (method, base_path) {
        ("GET", "/health") | ("GET", "/info") => {
            let info = build_worker_info(state);
            ("200 OK", serde_json::to_vec(&info).unwrap())
        }
        ("GET", "/stream/params") => {
            match state.matrix(query_matrix_idx).ok().and_then(|s| s.stream.as_ref()) {
                Some(srv) => {
                    let wire = StreamParamsWire::from_server(state.security, srv);
                    ("200 OK", serde_json::to_vec(&wire).unwrap())
                }
                None => (
                    "404 Not Found",
                    err_json("StreamReinsPIRe not enabled on this worker"),
                ),
            }
        }
        ("POST", "/session/ksk") => {
            let req: KskUploadRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let mut uploads = Vec::with_capacity(req.rows_b_b64.len());
            for row in &req.rows_b_b64 {
                let mut b = Vec::with_capacity(row.len());
                for poly_b64 in row {
                    match decode_u64_slice(poly_b64) {
                        Ok(p) => b.push(p),
                        Err(e) => return ("400 Bad Request", err_json(e)),
                    }
                }
                uploads.push(KskUpload { b });
            }
            state.stage_session_ksk(req.session_id.clone(), uploads, req.matrix_idx as usize);
            (
                "200 OK",
                serde_json::to_vec(&serde_json::json!({
                    "ok": true,
                    "session_id": req.session_id,
                    "wavefront_prestaged": true,
                }))
                .unwrap(),
            )
        }
        ("POST", "/query") => {
            let req: QueryRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let tab = match hex_decode_fixed::<32>(&req.tab_hex) {
                Ok(c) => c,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let query = match BASE64.decode(&req.query_b64) {
                Ok(b) => b,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let (receipt, stream) = match state.execute_query(
                req.matrix_idx as usize,
                tab,
                req.seq,
                req.fee,
                req.min_slot,
                req.m_rows,
                &query,
                &req.session_id,
            ) {
                Ok(v) => v,
                Err((status, msg)) => return (status, err_json(msg)),
            };
            let resp = QueryResponse {
                receipt_hex: hex_encode(&receipt.to_bytes()),
                stream_b64: BASE64.encode(stream.to_bytes()),
            };
            ("200 OK", serde_json::to_vec(&resp).unwrap())
        }
        ("POST", "/v1/tab/register") => handle_tab_register(state, body),
        ("POST", "/v1/tab/tick") => {
            let req: TabTickRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            let wire = match hex_decode_fixed::<{ dreggference_wire::tab_voucher::TAB_TICK_WIRE_BYTES }>(
                &req.tick_hex,
            ) {
                Ok(w) => w,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            match state.verify_tab_tick_wire(&wire) {
                Ok(ack) => (
                    "200 OK",
                    serde_json::to_vec(&TabTickResponse {
                        delta_ticks: ack.delta_ticks,
                        highest_tick: ack.highest_tick,
                        accrued_payout: ack.accrued_payout,
                    })
                    .unwrap(),
                ),
                Err(e) => ("403 Forbidden", err_json(e)),
            }
        }
        ("POST", "/v1/tab/claim") => {
            let req: TabClaimRequest = match serde_json::from_slice(body) {
                Ok(r) => r,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            match handle_tab_claim(state, req) {
                Ok(rep) => ("200 OK", serde_json::to_vec(&rep).unwrap()),
                Err((status, msg)) => (status, err_json(msg)),
            }
        }
        ("POST", "/v1/pool/deposit") => handle_pool_deposit(state, body),
        ("GET", "/v1/pool/merkle-proof") => handle_pool_merkle_proof_query(state, query_str),
        ("POST", "/v1/pool/merkle-proof") => handle_pool_merkle_proof_post(state, body),
        ("POST", "/v1/pool/open-tab") => handle_pool_open_tab(state, body),
        ("POST", "/v1/pool/attest-open") => handle_pool_attest_open(state, body),
        _ => ("404 Not Found", err_json("not found")),
    }
}

fn get_pool_ledger(
    state: &WorkerState,
    pool_id: &[u8; 32],
) -> Result<Arc<Mutex<AnonPoolLedger>>, (&'static str, Vec<u8>)> {
    state
        .anon_pools
        .lock()
        .unwrap()
        .get(pool_id)
        .cloned()
        .ok_or_else(|| ("404 Not Found", err_json("unknown anon pool_id")))
}

fn handle_pool_deposit(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolDepositRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let id_leaf = match hex_decode_fixed::<32>(&req.id_leaf_hex) {
        Ok(l) => l,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let qsag_bytes = match req.funding_mode.as_str() {
        "direct" => None,
        "qsag_atomic_1tx" => {
            let Some(profile) = req.qsag_profile else {
                return (
                    "400 Bad Request",
                    err_json("qsag_profile is required for qsag_atomic_1tx funding"),
                );
            };
            let Some(ref b64) = req.qsag_spend_ix_b64 else {
                return (
                    "400 Bad Request",
                    err_json("qsag_spend_ix_b64 is required for qsag_atomic_1tx funding"),
                );
            };
            let raw = match BASE64.decode(b64) {
                Ok(b) => b,
                Err(e) => return ("400 Bad Request", err_json(e)),
            };
            Some((profile, raw))
        }
        other => {
            return (
                "400 Bad Request",
                err_json(format!("unsupported funding_mode '{other}'")),
            )
        }
    };

    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let mut guard = ledger.lock().unwrap();
    let qsag_ref = qsag_bytes
        .as_ref()
        .map(|(profile, raw)| (*profile, raw.as_slice()));
    let (leaf_index, pool_root, deposit_ix) =
        match guard.deposit_leaf(id_leaf, req.amount, qsag_ref) {
            Ok(v) => v,
            Err(e) => return (e.http_status(), err_json(e)),
        };
    let depth = guard.state().depth();
    let denomination = guard.state().denomination();
    let next_leaf_index = guard.state().next_leaf_index();
    drop(guard);

    let (pool_pda, _) = anon_pool_pda(&state.program_id, &pool_id);
    let (pool_vault_pda, _) = anon_pool_vault_pda(&state.program_id, &pool_id);
    let resp = PoolDepositResponse {
        pool_id_hex: hex_encode(&pool_id),
        pool_pda: pool_pda.to_string(),
        pool_vault_pda: pool_vault_pda.to_string(),
        depth,
        denomination,
        leaf_index,
        pool_root_hex: hex_encode(&pool_root),
        next_leaf_index,
        deposit_ix_data_b64: BASE64.encode(&deposit_ix.data),
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn respond_pool_merkle_proof(
    state: &WorkerState,
    pool_id: [u8; 32],
    leaf_index: u32,
) -> (&'static str, Vec<u8>) {
    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let guard = ledger.lock().unwrap();
    let Some(proof) = guard.merkle_proof_detailed(leaf_index) else {
        return (
            "404 Not Found",
            err_json(format!("leaf_index {leaf_index} out of range")),
        );
    };
    let depth = guard.state().depth();
    let denomination = guard.state().denomination();
    drop(guard);

    let resp = PoolMerkleProofResponse {
        pool_id_hex: hex_encode(&pool_id),
        depth,
        denomination,
        leaf_index,
        pool_root_hex: hex_encode(&proof.pool_root),
        spend_ticket_nonce_hex: hex_encode(&spend_ticket_nonce(&pool_id)),
        merkle_sibs_hex: proof.merkle_sibs.iter().map(|s| hex_encode(s)).collect(),
        merkle_dirs: proof.merkle_dirs,
        is_checkpoint_root: proof.is_checkpoint_root,
        checkpoint_root_hex: proof.checkpoint_root.as_ref().map(|r| hex_encode(r)),
        current_root_hex: Some(hex_encode(&proof.current_root)),
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn handle_pool_merkle_proof_query(state: &WorkerState, query_str: &str) -> (&'static str, Vec<u8>) {
    let mut pool_id_hex: Option<&str> = None;
    let mut leaf_index: Option<u32> = None;
    for kv in query_str.split('&') {
        if let Some(v) = kv.strip_prefix("pool_id=") {
            pool_id_hex = Some(v);
        } else if let Some(v) = kv.strip_prefix("leaf_index=") {
            leaf_index = v.parse().ok();
        }
    }
    let Some(pid_str) = pool_id_hex else {
        return ("400 Bad Request", err_json("missing pool_id query parameter"));
    };
    let Some(idx) = leaf_index else {
        return (
            "400 Bad Request",
            err_json("missing or invalid leaf_index query parameter"),
        );
    };
    let pool_id = match hex_decode_fixed::<32>(pid_str) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    respond_pool_merkle_proof(state, pool_id, idx)
}

fn handle_pool_merkle_proof_post(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolMerkleProofRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    respond_pool_merkle_proof(state, pool_id, req.leaf_index)
}

/// RAII guard releasing an in-flight nullifier reservation if an open aborts before commit.
struct InFlightNullifierGuard {
    ledger: Arc<Mutex<AnonPoolLedger>>,
    nullifier: [u8; 32],
    committed: bool,
}

impl Drop for InFlightNullifierGuard {
    fn drop(&mut self) {
        if !self.committed {
            if let Ok(mut g) = self.ledger.lock() {
                g.release_in_flight(&self.nullifier);
            }
        }
    }
}

/// Submit a signed Solana `v0` transaction (`VersionedTransaction`) with an on-chain Address
/// Lookup Table via JSON-RPC `sendTransaction` and wait for confirmation.
fn submit_v0_open_anon_pool_rpc(
    rpc_url: &str,
    rpc: &RpcChainClient,
    payer: &Keypair,
    att_ix: solana_instruction::Instruction,
    open_ix: solana_instruction::Instruction,
    alt_address: Address,
) -> Result<String, String> {
    let alt_data = rpc
        .get_account_data(&alt_address)
        .map_err(|e| format!("fetch lookup table {alt_address}: {e}"))?
        .ok_or_else(|| format!("lookup table account {alt_address} not found on chain"))?;
    let alt_addresses = decode_address_lookup_table_addresses(&alt_data)?;
    let lookup_table = AddressLookupTableAccount {
        key: alt_address,
        addresses: alt_addresses,
    };

    let agent = ureq::AgentBuilder::new()
        .timeout(Duration::from_secs(30))
        .build();
    let rpc_call = |method: &str, params: JsonValue| -> Result<JsonValue, String> {
        let payload = json!({"jsonrpc": "2.0", "id": 1, "method": method, "params": params});
        let resp: JsonValue = agent
            .post(rpc_url)
            .set("Content-Type", "application/json")
            .send_json(payload)
            .map_err(|e| format!("RPC {method} transport: {e}"))?
            .into_json()
            .map_err(|e| format!("RPC {method} json: {e}"))?;
        if let Some(err) = resp.get("error") {
            return Err(format!("RPC {method} error: {err}"));
        }
        resp.get("result")
            .cloned()
            .ok_or_else(|| format!("RPC {method} missing result"))
    };

    let bh_res = rpc_call("getLatestBlockhash", json!([{"commitment": "confirmed"}]))?;
    let bh_str = bh_res["value"]["blockhash"]
        .as_str()
        .ok_or_else(|| format!("missing blockhash in {bh_res}"))?;
    let bh_bytes = bs58::decode(bh_str)
        .into_vec()
        .map_err(|e| format!("decode blockhash: {e}"))?;
    let bh_arr: [u8; 32] = bh_bytes
        .try_into()
        .map_err(|_| "decoded blockhash is not 32 bytes".to_string())?;
    let blockhash = Hash::new_from_array(bh_arr);

    let (_v0_tx, wire) =
        build_open_anon_pool_v0_tx(payer, att_ix, open_ix, blockhash, Some(lookup_table))?;
    let b64 = BASE64.encode(&wire);
    let send_res = rpc_call(
        "sendTransaction",
        json!([b64, {"encoding": "base64", "preflightCommitment": "confirmed", "skipPreflight": false, "maxSupportedTransactionVersion": 0}]),
    )?;
    let sig = send_res
        .as_str()
        .ok_or_else(|| format!("sendTransaction returned non-string: {send_res}"))?
        .to_string();

    let deadline = Instant::now() + Duration::from_secs(45);
    while Instant::now() < deadline {
        let st = rpc_call(
            "getSignatureStatuses",
            json!([[sig], {"searchTransactionHistory": true}]),
        )?;
        if let Some(entry) = st["value"].as_array().and_then(|a| a.first()) {
            if !entry.is_null() {
                if let Some(err) = entry.get("err") {
                    if !err.is_null() {
                        return Err(format!("v0 open tx failed on chain: {err}"));
                    }
                }
                let status = entry
                    .get("confirmationStatus")
                    .and_then(|v| v.as_str())
                    .unwrap_or("");
                if status == "confirmed" || status == "finalized" {
                    return Ok(sig);
                }
            }
        }
        thread::sleep(Duration::from_millis(250));
    }
    Err(format!("v0 open tx confirmation timeout for {sig}"))
}

fn handle_pool_open_tab(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolOpenTabRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if req.bundle_b64.len() > MAX_POOL_BUNDLE_B64_LEN {
        return (
            "413 Payload Too Large",
            err_json("bundle_b64 exceeds maximum DRGDEL02 bundle size"),
        );
    }
    let pool_id = match hex_decode_fixed::<32>(&req.pool_id_hex) {
        Ok(id) => id,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let bundle_bytes = match BASE64.decode(&req.bundle_b64) {
        Ok(b) => b,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if bundle_bytes.len() > MAX_POOL_BUNDLE_BYTES {
        return (
            "413 Payload Too Large",
            err_json("decoded bundle exceeds 768 KiB limit"),
        );
    }
    let pq_key = match &req.pq_key_hex {
        Some(h) => match hex_decode_fixed::<64>(h) {
            Ok(raw) => Some(decode_baggy_pk(&raw)),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let pq_signature = match &req.pq_signature_b64 {
        Some(b64) => {
            if b64.len() > MAX_POOL_PQ_SIG_B64_LEN {
                return (
                    "413 Payload Too Large",
                    err_json("pq_signature_b64 exceeds maximum Baggy signature size"),
                );
            }
            match BASE64.decode(b64) {
                Ok(b) => Some(b),
                Err(e) => return ("400 Bad Request", err_json(e)),
            }
        }
        None => None,
    };
    let refund_owner = match &req.refund_owner_hex {
        Some(h) => match hex_decode_fixed::<32>(h) {
            Ok(pk) => Some(pk),
            Err(e) => return ("400 Bad Request", err_json(e)),
        },
        None => None,
    };
    let terms = match req.terms.to_terms() {
        Ok(t) => t,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let current_slot = req.current_slot;
    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    // The worker must be able to verify the ticks of the escrow it is about to open.
    if state.tab_verifiers.lock().unwrap().len() >= MAX_TABS {
        return (
            "503 Service Unavailable",
            err_json("tab_verifiers capacity exceeded"),
        );
    }

    // Phase 1 (under lock, microseconds): policy/PQ-leg/root/nullifier precheck + atomic reservation.
    let (pending, vault, peers, peer_keys, deadline, lookup_table, worker_ed448_id) = {
        let mut guard = ledger.lock().unwrap();
        let pending = match guard.precheck_and_reserve_open_tab(
            &bundle_bytes,
            pq_key.as_ref(),
            pq_signature.as_deref(),
            &terms,
            refund_owner,
            current_slot,
        ) {
            Ok(p) => p,
            Err(e) => return (e.http_status(), err_json(e)),
        };
        let vault = guard.vault().clone();
        let peers = guard.policy().attest_peers.clone();
        let peer_keys = guard.policy().attest_peer_keys.clone();
        let deadline = guard.policy().attest_deadline;
        let lookup_table = guard.policy().lookup_table;
        let worker_ed448_id = guard.policy().worker_ed448_id;
        (pending, vault, peers, peer_keys, deadline, lookup_table, worker_ed448_id)
    };
    let mut in_flight = InFlightNullifierGuard {
        ledger: Arc::clone(&ledger),
        nullifier: pending.prepared.claim.nullifier,
        committed: false,
    };

    // Phase 2 (lock-free, multi-core parallel): full zero-knowledge proof verification!
    let prepared = match pending.verify_zk_proof() {
        Ok(p) => p,
        Err(e) => return (e.http_status(), err_json(e)),
    };

    // This node verified the bundle; if it is a pinned attester it vouches for the claim.
    let message = prepared.claim.verified_open_message();
    let node_pk = state.worker_sk.verifying_key().to_bytes();
    let node_attestation = vault
        .slot_of(&node_pk)
        .map(|_| (node_pk, state.worker_sk.sign(&message).to_bytes()));

    let mut quorum = QuorumCollection::default();
    let mut tx_signature = None;
    if req.submit_onchain {
        let peer_req = PoolAttestOpenRequest {
            pool_id_hex: hex_encode(&pool_id),
            bundle_b64: req.bundle_b64.clone(),
            pq_key_hex: req.pq_key_hex.clone(),
            pq_signature_b64: req.pq_signature_b64.clone(),
            terms: req.terms.clone(),
            refund_owner_hex: Some(hex_encode(&prepared.binding.refund_owner)),
            current_slot,
            worker_hex: hex_encode(&node_pk),
            worker_ed448_id_hex: hex_encode(&worker_ed448_id),
        };
        quorum = match collect_quorum_attestations_pinned(
            &vault,
            &prepared.claim,
            node_attestation,
            &peers,
            &peer_keys,
            &peer_req,
            deadline,
        ) {
            Ok(q) => q,
            Err(e) => return ("500 Internal Server Error", err_json(e)),
        };
        if !quorum.is_complete() {
            return (
                "503 Service Unavailable",
                err_json(format!(
                    "no {}-of-{} attestation quorum within {deadline:?}: {}",
                    quorum.threshold,
                    vault.num_attesters(),
                    quorum.summary()
                )),
            );
        }
        if let Some(ref rpc_url) = state.rpc_url {
            let att_ix = match ix_verified_open_attestation(&quorum.signers, 1) {
                Ok(ix) => ix,
                Err(e) => return ("500 Internal Server Error", err_json(format!("{e:?}"))),
            };
            let mut rpc = match RpcChainClient::new(rpc_url) {
                Ok(r) => r,
                Err(e) => return ("500 Internal Server Error", err_json(e)),
            };
            if quorum.signers.len() > POOL_ATTEST_K_MAX_LEGACY_TX || lookup_table.is_some() {
                let Some(alt_addr) = lookup_table else {
                    return (
                        "400 Bad Request",
                        err_json("an attested open with k > 3 requires policy.lookup_table (Solana Address Lookup Table) for v0 packet MTU fit"),
                    );
                };
                match submit_v0_open_anon_pool_rpc(
                    rpc_url,
                    &rpc,
                    &state.worker_kp,
                    att_ix,
                    prepared.open_ix.clone(),
                    alt_addr,
                ) {
                    Ok(sig) => tx_signature = Some(sig),
                    Err(e) => return ("500 Internal Server Error", err_json(e)),
                }
            } else {
                let ixs = [att_ix, prepared.open_ix.clone()];
                match rpc.send_and_confirm(&ixs, &state.worker_kp, &[&state.worker_kp]) {
                    Ok(tx) => tx_signature = Some(tx.signature),
                    Err(e) => return ("500 Internal Server Error", err_json(e)),
                }
            }
        }
    }

    // The verifier of the escrow this open creates, built from the terms the claim commits.
    let open: &OpenPqTabArgs = &prepared.binding.open;
    let tab_address = Address::new_from_array(prepared.binding.tab);
    let (payword_id, chain_id) = pool_payword_chain(
        &pool_id,
        &prepared.binding.nullifier,
        &open.payer_pq_root,
        &state.worker_kp.pubkey(),
        &open.worker_ed448_id,
    );
    let verifier = match TabTickVerifier::new(
        payword_id,
        open.allowance_id,
        chain_id,
        open.pay_root,
        open.max_ticks,
        open.unit_price,
        MAX_CLAIM_STEP_TICKS,
    ) {
        Ok(v) => v,
        Err(e) => return ("400 Bad Request", err_json(format!("escrow terms: {e}"))),
    };

    let mut guard = ledger.lock().unwrap();
    if let Err(e) = guard.commit_open_tab(&prepared) {
        return (e.http_status(), err_json(e));
    }
    in_flight.committed = true;
    drop(guard);

    // The worker serves the new escrow from now on.
    if let Err(e) = state.register_tab(verifier, 0, tab_address) {
        return ("503 Service Unavailable", err_json(e));
    }

    let (pool_pda, _) = anon_pool_pda(&state.program_id, &pool_id);
    let (pool_vault_pda, _) = anon_pool_vault_pda(&state.program_id, &pool_id);
    let (nullifier_pda, _) =
        pool_nullifier_pda(&state.program_id, &pool_id, &prepared.binding.nullifier);
    let resp = PoolOpenTabResponse {
        pool_id_hex: hex_encode(&pool_id),
        pool_pda: pool_pda.to_string(),
        pool_vault_pda: pool_vault_pda.to_string(),
        nullifier_pda: nullifier_pda.to_string(),
        tab: tab_address.to_string(),
        tab_hex: hex_encode(&prepared.binding.tab),
        open_args_hex: hex_encode(&prepared.binding.open.encode()),
        refund_owner_hex: hex_encode(&prepared.binding.refund_owner),
        chan_nym_hex: hex_encode(&prepared.binding.chan_nym),
        nullifier_hex: hex_encode(&prepared.binding.nullifier),
        pool_root_hex: hex_encode(&prepared.claim.pool_root),
        denomination: prepared.binding.denomination,
        spent_slot: prepared.binding.spent_slot,
        open_tab_ix_data_b64: BASE64.encode(&prepared.open_ix.data),
        attestation_message_b64: BASE64.encode(message),
        node_attestation_hex: node_attestation
            .map(|(pk, sig)| hex_encode(&[&pk[..], &sig[..]].concat())),
        quorum_attestations_hex: quorum
            .signers
            .iter()
            .map(|(pk, sig)| hex_encode(&[&pk[..], &sig[..]].concat()))
            .collect(),
        blamed_peers: quorum
            .blamed
            .iter()
            .map(|(peer, why)| format!("{peer}: {why:?}"))
            .collect(),
        tx_signature,
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

fn handle_pool_attest_open(state: &WorkerState, body: &[u8]) -> (&'static str, Vec<u8>) {
    let req: PoolAttestOpenRequest = match serde_json::from_slice(body) {
        Ok(r) => r,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    if req.bundle_b64.len() > MAX_POOL_BUNDLE_B64_LEN {
        return (
            "413 Payload Too Large",
            err_json("bundle_b64 exceeds maximum DRGDEL02 bundle size"),
        );
    }
    let parsed = (|| {
        let pool_id = hex_decode_fixed::<32>(&req.pool_id_hex)?;
        let worker = hex_decode_fixed::<32>(&req.worker_hex)?;
        let worker_ed448_id = hex_decode_fixed::<32>(&req.worker_ed448_id_hex)?;
        let terms = req.terms.to_terms()?;
        let refund_owner = req
            .refund_owner_hex
            .as_deref()
            .map(hex_decode_fixed::<32>)
            .transpose()?;
        let bundle = BASE64.decode(&req.bundle_b64).map_err(|e| e.to_string())?;
        if bundle.len() > MAX_POOL_BUNDLE_BYTES {
            return Err("decoded bundle exceeds 768 KiB limit".into());
        }
        let pq_key = req
            .pq_key_hex
            .as_deref()
            .map(hex_decode_fixed::<64>)
            .transpose()?
            .map(|raw| decode_baggy_pk(&raw));
        let pq_signature = match &req.pq_signature_b64 {
            Some(b64) => {
                if b64.len() > MAX_POOL_PQ_SIG_B64_LEN {
                    return Err("pq_signature_b64 exceeds maximum Baggy signature size".into());
                }
                Some(BASE64.decode(b64).map_err(|e| e.to_string())?)
            }
            None => None,
        };
        Ok::<_, String>((pool_id, worker, worker_ed448_id, terms, refund_owner, bundle, pq_key, pq_signature))
    })();
    let (pool_id, worker, worker_ed448_id, terms, refund_owner, bundle, pq_key, pq_signature) = match parsed {
        Ok(p) => p,
        Err(e) => return ("400 Bad Request", err_json(e)),
    };
    let ledger = match get_pool_ledger(state, &pool_id) {
        Ok(l) => l,
        Err(e) => return e,
    };
    let node_pk = state.worker_sk.verifying_key().to_bytes();
    let pending = {
        let guard = ledger.lock().unwrap();
        if guard.vault().slot_of(&node_pk).is_none() {
            return (
                "403 Forbidden",
                err_json("this node is not a pinned attester of the pool"),
            );
        }
        match guard.precheck_attest_open(
            &bundle,
            pq_key.as_ref(),
            pq_signature.as_deref(),
            &terms,
            refund_owner,
            req.current_slot,
            Address::new_from_array(worker),
            &worker_ed448_id,
        ) {
            Ok(p) => p,
            Err(e) => return (e.http_status(), err_json(e)),
        }
    };
    // Run CPU-intensive ZK proof verification completely lock-free!
    let claim = match pending.verify_zk_proof() {
        Ok(c) => c,
        Err(e) => return (e.http_status(), err_json(e)),
    };
    let signature = state.worker_sk.sign(&claim.verified_open_message());
    let resp = PoolAttestOpenResponse {
        pool_id_hex: hex_encode(&pool_id),
        attester_hex: hex_encode(&node_pk),
        signature_hex: hex_encode(&signature.to_bytes()),
    };
    ("200 OK", serde_json::to_vec(&resp).unwrap())
}

/// Outcome of [`collect_quorum_attestations`].
#[derive(Clone, Debug, Default)]
pub struct QuorumCollection {
    /// Signatures an open needs (`k`).
    pub threshold: usize,
    /// Accepted `(pubkey, signature)` in arrival order; `k` of them when complete.
    pub signers: Vec<([u8; 32], [u8; 64])>,
    /// Peers whose answer was evidence against them: a rogue key, a replay, or a signature
    /// that does not verify over this claim.
    pub blamed: Vec<(String, QuorumReject)>,
    /// Peers that answered with an error or a malformed body, or timed out.
    pub unavailable: Vec<(String, String)>,
    /// Honest answers the quorum could not use (vendor cap reached, or after completion).
    pub surplus: Vec<String>,
    /// Peers that had not answered when collection ended.
    pub pending: Vec<String>,
}

impl QuorumCollection {
    pub fn is_complete(&self) -> bool {
        self.threshold > 0 && self.signers.len() == self.threshold
    }

    /// One line for errors and logs.
    pub fn summary(&self) -> String {
        format!(
            "{}/{} valid, blamed {:?}, unavailable {:?}, surplus {:?}, pending {:?}",
            self.signers.len(),
            self.threshold,
            self.blamed,
            self.unavailable,
            self.surplus,
            self.pending
        )
    }
}

/// Collect the `k` signatures `vault`'s policy requires for `claim`: offer `own` first, then ask
/// every peer (`POST {peer}/v1/pool/attest-open` with `req`) in parallel and check each answer on
/// arrival with [`OpenQuorumBuilder`] (pinned key, distinct signer, vendor cap, strict signature
/// over this claim). Returns as soon as the `k`-th valid diverse signature arrives, so dead,
/// slow or lying peers cost nothing once `k` honest ones have answered; otherwise returns what it
/// has at `deadline`. Bad answers are classified, never fatal, and nothing unverified is kept.
pub fn collect_quorum_attestations<D: AsRef<[u8]>>(
    vault: &PoolVaultState<D>,
    claim: &PoolOpenClaim,
    own: Option<([u8; 32], [u8; 64])>,
    peers: &[String],
    req: &PoolAttestOpenRequest,
    deadline: Duration,
) -> Result<QuorumCollection, NodeError> {
    collect_quorum_attestations_pinned(
        vault,
        claim,
        own,
        peers,
        &BTreeMap::new(),
        req,
        deadline,
    )
}

/// Hardened quorum attestation collector with:
/// - bounded global peer-fetch thread concurrency (`MAX_GLOBAL_PEER_THREADS`),
/// - capped peer response body reading (`MAX_ATTEST_RESPONSE_BYTES = 4 KiB`),
/// - `pool_id_hex` verification against `claim.pool_id`,
/// - optional URL -> pubkey pinning (`peer_keys`), blaming any peer returning a mismatched key,
/// - honest-peer anti-framing: a valid signature echoing a remote peer's key on an unpinned URL
///   cannot frame an honest peer as malicious (while invalid signatures and self-replays of `own`
///   are strictly blamed).
pub fn collect_quorum_attestations_pinned<D: AsRef<[u8]>>(
    vault: &PoolVaultState<D>,
    claim: &PoolOpenClaim,
    own: Option<([u8; 32], [u8; 64])>,
    peers: &[String],
    peer_keys: &BTreeMap<String, [u8; 32]>,
    req: &PoolAttestOpenRequest,
    deadline: Duration,
) -> Result<QuorumCollection, NodeError> {
    let start = Instant::now();
    let mut builder = OpenQuorumBuilder::new(vault, claim)
        .map_err(|e| NodeError::Serialization(format!("pool roster: {e:?}")))?;
    let verify = |pk: &[u8; 32], msg: &[u8], sig: &[u8; 64]| {
        VerifyingKey::from_bytes(pk)
            .is_ok_and(|vk| vk.verify_strict(msg, &Signature::from_bytes(sig)).is_ok())
    };
    let strict = dreggference_wire::ed25519_strict::strict_point;
    let claim_msg = claim.verified_open_message();
    let own_pk = own.map(|(pk, _)| pk);
    let mut out = QuorumCollection {
        threshold: usize::from(vault.threshold_k()),
        ..QuorumCollection::default()
    };
    if let Some((pk, sig)) = own {
        builder.offer(&pk, &sig, verify, strict).map_err(|r| {
            NodeError::Serialization(format!("this node's own attestation is refused: {r:?}"))
        })?;
    }
    let body =
        Arc::new(serde_json::to_vec(req).map_err(|e| NodeError::Serialization(e.to_string()))?);
    let expected_pool_id = claim.pool_id;
    let (tx, rx) = mpsc::channel();
    let mut answered = vec![builder.is_complete(); peers.len()];
    if !builder.is_complete() {
        let connect_timeout = deadline.min(Duration::from_secs(5));
        for (i, peer) in peers.iter().enumerate() {
            let Some(slot) = ThreadSlot::try_acquire(&ACTIVE_PEER_THREADS, MAX_GLOBAL_PEER_THREADS)
            else {
                answered[i] = true;
                out.unavailable.push((
                    peer.clone(),
                    "peer fan-out concurrency cap reached".to_string(),
                ));
                continue;
            };
            let (tx, body) = (tx.clone(), Arc::clone(&body));
            let url = format!("{}/v1/pool/attest-open", peer.trim_end_matches('/'));
            thread::spawn(move || {
                let _slot = slot;
                let agent = ureq::AgentBuilder::new()
                    .timeout_connect(connect_timeout)
                    .timeout(deadline)
                    .build();
                let answer = agent
                    .post(&url)
                    .set("Content-Type", "application/json")
                    .send_bytes(&body)
                    .map_err(ureq_err_msg)
                    .and_then(|r| {
                        let mut buf = Vec::with_capacity(512);
                        r.into_reader()
                            .take(MAX_ATTEST_RESPONSE_BYTES as u64 + 1)
                            .read_to_end(&mut buf)
                            .map_err(|e| format!("read response: {e}"))?;
                        if buf.len() > MAX_ATTEST_RESPONSE_BYTES {
                            return Err(format!(
                                "peer response exceeds {MAX_ATTEST_RESPONSE_BYTES} B limit"
                            ));
                        }
                        serde_json::from_slice::<PoolAttestOpenResponse>(&buf)
                            .map_err(|e| format!("malformed response: {e}"))
                    })
                    .and_then(|r| {
                        let resp_pool = hex_decode_fixed::<32>(&r.pool_id_hex)?;
                        if resp_pool != expected_pool_id {
                            return Err("response pool_id does not match requested pool".into());
                        }
                        Ok((
                            hex_decode_fixed::<32>(&r.attester_hex)?,
                            hex_decode_fixed::<64>(&r.signature_hex)?,
                        ))
                    });
                let _ = tx.send((i, answer));
            });
        }
    }
    drop(tx);
    while !builder.is_complete() {
        let Some(left) = deadline.checked_sub(start.elapsed()) else {
            break;
        };
        let Ok((i, answer)) = rx.recv_timeout(left) else {
            break;
        };
        answered[i] = true;
        match answer {
            Err(e) => out.unavailable.push((peers[i].clone(), e)),
            Ok((pk, sig)) => {
                // If this peer URL is pinned to a specific attester pubkey, reject spoofing immediately.
                let peer_norm = peers[i].trim_end_matches('/');
                if let Some(expected_pk) = peer_keys
                    .get(&peers[i])
                    .or_else(|| peer_keys.get(peer_norm))
                {
                    if expected_pk != &pk {
                        out.blamed.push((peers[i].clone(), QuorumReject::NotPinned));
                        continue;
                    }
                }
                match builder.offer(&pk, &sig, verify, strict) {
                    Ok(_) => {}
                    Err(QuorumReject::Duplicate) => {
                        // Distinguish unambiguous misbehavior from unpinned valid-signature echo:
                        // 1. A bad signature claiming an already-seen key is always `BadSignature`.
                        // 2. Echoing our own locally-signed key is unambiguously a replay (`Duplicate`).
                        // 3. A valid signature for another remote peer's key (unpinned URL) cannot
                        //    reliably identify which responder echoed, so treat as `surplus` instead
                        //    of framing an honest peer!
                        if own_pk == Some(pk) {
                            out.blamed.push((peers[i].clone(), QuorumReject::Duplicate));
                        } else if !verify(&pk, &claim_msg, &sig) {
                            out.blamed.push((peers[i].clone(), QuorumReject::BadSignature));
                        } else {
                            out.surplus.push(peers[i].clone());
                        }
                    }
                    Err(r) if r.blames_peer() => out.blamed.push((peers[i].clone(), r)),
                    Err(_) => out.surplus.push(peers[i].clone()),
                }
            }
        }
    }
    out.pending = peers
        .iter()
        .zip(&answered)
        .filter(|(_, done)| !**done)
        .map(|(p, _)| p.clone())
        .collect();
    out.signers = builder.signers().to_vec();
    Ok(out)
}

/// Compute units one `CLAIM_PQ_TAB_TICKS` checkpoint may need: a fixed part for the accounts and
/// transfers, and one `sol_keccak256` per `PayWord` step.
fn tab_claim_compute_units(steps: u32) -> u32 {
    (200_000 + 160 * steps).min(1_400_000)
}

/// Land `voucher` on the `DRGTAB01` escrow `tab` as `CLAIM_PQ_TAB_TICKS` checkpoints, one
/// transaction each, on any [`ChainClient`]. The claim is permissionless: `fee_payer` only pays
/// the transaction fees, and the payout goes to the payees the escrow, the protocol config and
/// the model record commit (the worker's bond vault when a `$DREGG` payout auto-compounds).
pub fn submit_tab_claim<C: ChainClient>(
    chain: &mut C,
    program_id: &Address,
    fee_payer: &Keypair,
    tab: &Address,
    voucher: &TabTickVoucher,
) -> Result<TabClaimResponse, NodeError> {
    let escrow = chain
        .fetch_tab(tab)?
        .ok_or_else(|| NodeError::Dispute(format!("tab {tab} missing on chain")))?;
    if voucher.tab_id != escrow.payword_id || voucher.allowance_id != escrow.allowance_id {
        return Err(NodeError::Dispute(format!(
            "voucher does not name tab {tab} and its allowance"
        )));
    }
    let worker = Address::new_from_array(escrow.worker);
    let cfg = chain.fetch_config(program_id)?;
    let model = chain.fetch_model(program_id, escrow.model_id)?;
    let treasury = Address::new_from_array(cfg.builder_treasury);
    let royalty = Address::new_from_array(model.creator_royalty_pubkey);
    let (payees, token) = if escrow.is_native_sol() {
        (
            TabPayees {
                worker,
                treasury,
                royalty,
            },
            None,
        )
    } else {
        let mint = Address::new_from_array(escrow.payment_mint);
        let token_program = chain
            .get_account_owner(&mint)?
            .ok_or_else(|| NodeError::Dispute(format!("mint {mint} missing")))?;
        let bond = chain.fetch_operator_bond(program_id, &worker)?;
        let worker_dst = if escrow.payment_mint == cfg.dregg_mint && bond.can_compound() {
            Address::new_from_array(bond.vault)
        } else {
            derive_ata(&worker, &mint, &token_program)
        };
        (
            TabPayees {
                worker: worker_dst,
                treasury: derive_ata(&treasury, &mint, &token_program),
                royalty: derive_ata(&royalty, &mint, &token_program),
            },
            Some(TabToken {
                mint,
                token_program,
            }),
        )
    };

    let mut signatures = Vec::new();
    let mut compute_units = 0u64;
    let mut settled = escrow.settled_tick;
    for claim in pq_tab_claim_checkpoints(&escrow.chain_id, escrow.settled_tick, voucher) {
        let ixs = [
            ComputeBudgetInstruction::set_compute_unit_limit(tab_claim_compute_units(
                claim.tick - settled,
            )),
            ix_claim_pq_tab_ticks(
                program_id,
                tab,
                &worker,
                escrow.model_id,
                &payees,
                token,
                &claim,
            ),
        ];
        let tx = chain.send_and_confirm(&ixs, fee_payer, &[fee_payer])?;
        settled = claim.tick;
        compute_units += tx.compute_units;
        signatures.push(tx.signature);
    }
    let claimed_ticks = settled - escrow.settled_tick;
    Ok(TabClaimResponse {
        settled_tick: settled,
        claimed_ticks,
        payout: u64::from(claimed_ticks) * escrow.unit_price,
        signatures,
        compute_units,
    })
}

// -----------------------------------------------------------------------------------------------
// Persistent Pooled Binary (`DRGBIN01`) + HTTP/1.1 Keep-Alive Clients
// -----------------------------------------------------------------------------------------------

struct PooledDrgBin {
    reader: BufReader<TcpStream>,
    writer: TcpStream,
}

pub struct HttpWorkerClient {
    base_url: String,
    tcp_addr: String,
    agent: ureq::Agent,
    bin_pool: Mutex<Option<PooledDrgBin>>,
    bin_read_timeout: Duration,
    next_stream_id: AtomicU32,
    tcp_conns_opened: AtomicU64,
    bin_uplink_bytes: AtomicU64,
    bin_downlink_bytes: AtomicU64,
}

fn extract_host_port(base_url: &str) -> String {
    let trimmed = base_url
        .strip_prefix("http://")
        .or_else(|| base_url.strip_prefix("https://"))
        .unwrap_or(base_url);
    trimmed.split('/').next().unwrap_or(trimmed).to_string()
}

impl HttpWorkerClient {
    pub fn new(base_url: impl Into<String>) -> Self {
        let base_url = base_url.into().trim_end_matches('/').to_string();
        let tcp_addr = extract_host_port(&base_url);
        let agent = ureq::AgentBuilder::new()
            .timeout_connect(Duration::from_secs(15))
            .timeout_read(Duration::from_secs(240))
            .timeout_write(Duration::from_secs(60))
            .build();
        Self {
            base_url,
            tcp_addr,
            agent,
            bin_pool: Mutex::new(None),
            bin_read_timeout: Duration::from_secs(120),
            next_stream_id: AtomicU32::new(1),
            tcp_conns_opened: AtomicU64::new(0),
            bin_uplink_bytes: AtomicU64::new(0),
            bin_downlink_bytes: AtomicU64::new(0),
        }
    }

    /// How long one `DRGBIN01` reply may take.
    pub fn with_bin_read_timeout(mut self, timeout: Duration) -> Self {
        self.bin_read_timeout = timeout;
        self
    }

    pub fn tcp_connections_opened(&self) -> u64 {
        self.tcp_conns_opened.load(Ordering::Relaxed)
    }

    pub fn bin_uplink_bytes(&self) -> u64 {
        self.bin_uplink_bytes.load(Ordering::Relaxed)
    }

    pub fn bin_downlink_bytes(&self) -> u64 {
        self.bin_downlink_bytes.load(Ordering::Relaxed)
    }

    fn send_bin_frame(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let mut guard = self.bin_pool.lock().unwrap();
        for attempt in 0..2 {
            if guard.is_none() {
                let mut stream = TcpStream::connect(&self.tcp_addr)
                    .map_err(|e| NodeError::Http(format!("DRGBIN01 connect {}: {e}", self.tcp_addr)))?;
                let _ = stream.set_nodelay(true);
                let _ = stream.set_read_timeout(Some(self.bin_read_timeout));
                let _ = stream.set_write_timeout(Some(Duration::from_secs(60)));
                stream.write_all(&DRGBIN_MAGIC)?;
                stream.flush()?;
                let writer = stream.try_clone()?;
                *guard = Some(PooledDrgBin {
                    reader: BufReader::new(stream),
                    writer,
                });
                self.tcp_conns_opened.fetch_add(1, Ordering::Relaxed);
            }
            let conn = guard.as_mut().unwrap();
            let sent = match frame.write_to(&mut conn.writer) {
                Ok(n) => n,
                Err(_) if attempt == 0 => {
                    *guard = None;
                    continue;
                }
                Err(e) => return Err(NodeError::Io(e)),
            };
            self.bin_uplink_bytes
                .fetch_add(sent as u64, Ordering::Relaxed);
            match DrgBinFrame::read_from(&mut conn.reader) {
                Ok(Some(resp)) => {
                    let recvd = crate::binwire::FRAME_HEADER_LEN + resp.payload.len();
                    self.bin_downlink_bytes
                        .fetch_add(recvd as u64, Ordering::Relaxed);
                    if resp.op == OP_ERROR {
                        let msg = String::from_utf8_lossy(&resp.payload).into_owned();
                        return Err(NodeError::Http(format!("DRGBIN01 server error: {msg}")));
                    }
                    if resp.stream_id != frame.stream_id || resp.op != (frame.op | OP_RESP_BIT) {
                        return Err(NodeError::Serialization("DRGBIN01 frame mismatch".into()));
                    }
                    return Ok((resp, recvd));
                }
                // A reply that is merely late must not be asked for again.
                Err(e) if matches!(e.kind(), std::io::ErrorKind::WouldBlock | std::io::ErrorKind::TimedOut) => {
                    *guard = None;
                    return Err(NodeError::Http(format!("DRGBIN01 reply from {} timed out", self.tcp_addr)));
                }
                Ok(None) | Err(_) if attempt == 0 => {
                    *guard = None;
                    continue;
                }
                Ok(None) => return Err(NodeError::Http("DRGBIN01 connection closed by peer".into())),
                Err(e) => return Err(NodeError::Io(e)),
            }
        }
        Err(NodeError::Http("DRGBIN01 retry exhausted".into()))
    }

    /// Send a `DRGBIN01` frame over HTTP/1.1 `Keep-Alive` (`POST /bin`, `application/octet-stream`).
    pub fn post_http_bin(&self, frame: &DrgBinFrame) -> Result<(DrgBinFrame, usize), NodeError> {
        let raw = frame.encode_http_body();
        let resp = self
            .agent
            .post(&format!("{}/bin", self.base_url))
            .set("Content-Type", "application/octet-stream")
            .send_bytes(&raw)
            .map_err(|e| NodeError::Http(e.to_string()))?;
        let mut out = Vec::new();
        resp.into_reader()
            .take(MAX_HTTP_BODY as u64 + 1)
            .read_to_end(&mut out)
            .map_err(NodeError::Io)?;
        if out.len() > MAX_HTTP_BODY {
            return Err(NodeError::Http(
                "HTTP /bin response exceeds 32 MiB limit".into(),
            ));
        }
        let len = out.len();
        let decoded = DrgBinFrame::decode_http_body(&out)?;
        if decoded.op == OP_ERROR {
            return Err(NodeError::Http(
                String::from_utf8_lossy(&decoded.payload).into_owned(),
            ));
        }
        Ok((decoded, len))
    }

    /// Pre-stage session `ksk` over persistent `DRGBIN01` (`54.0 KiB` `Everyday80` / `108.0 KiB` `Standard128`,
    /// exact `STREAM_Q_BITS` packing, triggers immediate background wavefront `H' * vec(ksk)` on the worker!).
    pub fn stage_ksk_bin(
        &self,
        matrix_idx: u16,
        session_id: &str,
        uploads: &[KskUpload],
    ) -> Result<(), NodeError> {
        let payload = StageKskBin::encode(session_id, uploads)?;
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_STAGE_KSK,
            flags: 0,
            matrix_idx,
            payload,
        };
        let _ = self.send_bin_frame(&frame)?;
        Ok(())
    }

    /// Execute a **stream query** over persistent `DRGBIN01`: `b*` and the `y_root` come back, with
    /// `0 B` of `Y`.
    pub fn query_compact_bin(
        &self,
        matrix_idx: u16,
        req: &QueryBinReq,
    ) -> Result<(SignedStreamReceipt, StreamResponse, usize), NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_COMPACT,
            flags: FLAG_COMPACT_BSTAR_ONLY,
            matrix_idx,
            payload: req.encode(),
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryCompactBinResp::decode(&resp.payload)?;
        Ok((decoded.receipt, decoded.resp, wire_bytes))
    }

    /// Ask the worker over `DRGBIN01` (`OP_CLAIM_TAB`) to land its highest voucher of `tab`.
    pub fn claim_tab_bin(&self, tab: &[u8; 32]) -> Result<TabClaimResponse, NodeError> {
        let req = TabClaimRequest {
            tab_hex: hex_encode(tab),
        };
        let raw = self.call_bin(
            OP_CLAIM_TAB,
            &serde_json::to_vec(&req).map_err(|e| NodeError::Serialization(e.to_string()))?,
        )?;
        serde_json::from_slice(&raw).map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// One request over the persistent `DRGBIN01` socket; returns the response payload.
    pub fn call_bin(&self, op: u8, payload: &[u8]) -> Result<Vec<u8>, NodeError> {
        let stream_id = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame { stream_id, op, flags: 0, matrix_idx: 0, payload: payload.to_vec() };
        Ok(self.send_bin_frame(&frame)?.0.payload)
    }

    /// Fetch [`WorkerInfoResponse`] directly over the pooled `TCP_NODELAY` `DRGBIN01` socket
    /// (`OP_INFO`, zero HTTP/1.1 connection overhead).
    pub fn info_bin(&self) -> Result<WorkerInfoResponse, NodeError> {
        let raw = self.call_bin(OP_INFO, &[])?;
        serde_json::from_slice(&raw).map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Pre-stage ONE shared Galois key (`KskUpload`) for multi-row packed `StreamReinsPIRe`
    /// (`OP_STAGE_PACKED_KSK`) over the pooled `DRGBIN01` socket, triggering background wavefront
    /// `PackedStreamServerLayer::prestage_mask` across all hosted matrices.
    pub fn stage_packed_ksk_bin(
        &self,
        matrix_idx: u16,
        session_id: &str,
        packed_rows: u32,
        block_cols: u32,
        upload: &KskUpload,
    ) -> Result<usize, NodeError> {
        let payload = StagePackedKskBin::encode(session_id, packed_rows, block_cols, upload)?;
        let sent_bytes = payload.len();
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_STAGE_PACKED_KSK,
            flags: FLAG_PACKED_MULTI_ROW,
            matrix_idx,
            payload,
        };
        let _ = self.send_bin_frame(&frame)?;
        Ok(sent_bytes)
    }

    /// Execute a multi-row packed [`PackedStreamBatchQuery`] (`OP_QUERY_PACKED_COMPACT`) over the
    /// pooled `DRGBIN01` socket, returning `b*`-only [`QueryPackedCompactBinResp`] + wire bytes.
    pub fn query_packed_compact_bin(
        &self,
        matrix_idx: u16,
        req: &QueryPackedCompactBinReq,
    ) -> Result<(QueryPackedCompactBinResp, usize), NodeError> {
        let payload = req.encode()?;
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_QUERY_PACKED_COMPACT,
            flags: FLAG_COMPACT_BSTAR_ONLY | FLAG_PACKED_MULTI_ROW,
            matrix_idx,
            payload,
        };
        let (resp, wire_bytes) = self.send_bin_frame(&frame)?;
        let decoded = QueryPackedCompactBinResp::decode(&resp.payload)?;
        Ok((decoded, wire_bytes))
    }

    /// Stream one `108 B` post-quantum [`TabTickFrame`] (`DTIK0001`, `OP_PAY_TAB_TICK`) over the
    /// pooled `DRGBIN01` socket for `~114 ns` server-side `TabTickVerifier` verification.
    pub fn pay_tab_tick_bin(&self, tick: &TabTickFrame) -> Result<PayTabTickBinResp, NodeError> {
        let sid = self.next_stream_id.fetch_add(1, Ordering::Relaxed);
        let frame = DrgBinFrame {
            stream_id: sid,
            op: OP_PAY_TAB_TICK,
            flags: 0,
            matrix_idx: 0,
            payload: encode_pay_tab_tick_req(tick).to_vec(),
        };
        let (resp, _) = self.send_bin_frame(&frame)?;
        PayTabTickBinResp::decode(&resp.payload)
    }

    pub fn info(&self) -> Result<WorkerInfoResponse, NodeError> {
        self.agent
            .get(&format!("{}/info", self.base_url))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn stream_params(&self) -> Result<StreamParamsWire, NodeError> {
        self.stream_params_for_matrix(0)
    }

    pub fn stream_params_for_matrix(&self, matrix_idx: u32) -> Result<StreamParamsWire, NodeError> {
        self.agent
            .get(&format!(
                "{}/stream/params?matrix_idx={matrix_idx}",
                self.base_url
            ))
            .call()
            .map_err(|e| NodeError::Http(e.to_string()))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn upload_ksk(&self, session_id: &str, uploads: &[KskUpload]) -> Result<(), NodeError> {
        let req = KskUploadRequest {
            session_id: session_id.to_string(),
            rows_b_b64: uploads
                .iter()
                .map(|u| u.b.iter().map(|p| encode_u64_slice(p)).collect())
                .collect(),
            matrix_idx: 0,
        };
        self.agent
            .post(&format!("{}/session/ksk", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(e.to_string()))?;
        Ok(())
    }

    pub fn query(&self, req: &QueryRequest) -> Result<QueryResponse, NodeError> {
        self.agent
            .post(&format!("{}/query", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Ask the worker (`POST /v1/tab/register`) to read the escrow at `tab` from the chain and
    /// verify its ticks from now on. Registering an escrow twice returns its current state.
    pub fn register_tab(&self, tab: &[u8; 32]) -> Result<TabTickResponse, NodeError> {
        let req = TabRegisterRequest {
            tab_hex: hex_encode(tab),
        };
        self.agent
            .post(&format!("{}/v1/tab/register", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Pay one `DTIK0001` frame over JSON (`POST /v1/tab/tick`).
    pub fn pay_tab_tick(&self, tick: &TabTickFrame) -> Result<TabTickResponse, NodeError> {
        let req = TabTickRequest {
            tick_hex: hex_encode(&tick.to_wire_bytes()),
        };
        self.agent
            .post(&format!("{}/v1/tab/tick", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    /// Ask the worker (`POST /v1/tab/claim`) to land its highest voucher of `tab` on chain.
    pub fn claim_tab(&self, req: &TabClaimRequest) -> Result<TabClaimResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/tab/claim", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_deposit(&self, req: &PoolDepositRequest) -> Result<PoolDepositResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/pool/deposit", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_merkle_proof(
        &self,
        pool_id: &[u8; 32],
        leaf_index: u32,
    ) -> Result<PoolMerkleProofResponse, NodeError> {
        let url = format!(
            "{}/v1/pool/merkle-proof?pool_id={}&leaf_index={leaf_index}",
            self.base_url,
            hex_encode(pool_id)
        );
        self.agent
            .get(&url)
            .call()
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_open_tab(
        &self,
        req: &PoolOpenTabRequest,
    ) -> Result<PoolOpenTabResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/pool/open-tab", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }

    pub fn pool_attest_open(
        &self,
        req: &PoolAttestOpenRequest,
    ) -> Result<PoolAttestOpenResponse, NodeError> {
        self.agent
            .post(&format!("{}/v1/pool/attest-open", self.base_url))
            .send_json(req)
            .map_err(|e| NodeError::Http(ureq_err_msg(e)))?
            .into_json()
            .map_err(|e| NodeError::Serialization(e.to_string()))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::channel::{PqTabPayer, StreamAnswer};
    use crate::inference::StreamReinsPireClient;
    use dark_pouw::stream_reinspire::DirectStreamSketch;
    use dark_pouw::xof::SeedSource;
    use base64::engine::general_purpose::URL_SAFE_NO_PAD;
    use dreggference_wire::anon_pool::{
        blake3_compress_pair, check_verified_open_attestation, encode_qsag_spend_atomic_1tx,
        encode_verified_open_attestation, redelegation_ticket_nonce, verify_merkle_inclusion_with,
        OpenAnonPoolTabArgs, OpenAttestation, PoolAttester, PoolQuorumPolicy, ANON_POOL_DEPTH,
        ANON_POOL_FAST_DEPTH, QSAG_EV80_SIG_BYTES, QSAG_EV80_SPEND_IX_BYTES,
        QSAG_PROFILE_EV80_1TX,
    };
    use dreggference_wire::protocol::ix as proto_ix;
    use p256::ecdsa::{signature::hazmat::PrehashSigner, Signature as P256Sig, SigningKey as P256Sk};
    use panzk_passkey::delegation::{
        delegation_challenge, derive_pool_nullifier_key, es256_cose_key, pool_chan_nym,
        pool_id_leaf, pool_merkle_root, pool_nullifier, ChannelDelegationScope,
        PoolDelegationBundle, PoolWitness, DEFAULT_STATEMENT_BASE,
    };
    use panzk_passkey::statement::Assertion;
    use panzk_passkey::zk_passkey::PasskeyProfile;
    use qsag_core::baggy::{
        baggy_reference_keygen, baggy_reference_sign, BaggyKeyBinding, BaggyPublicKey,
    };
    use qsag_core::tsw_baggy::PqSecretKey;
    use sha2::{Digest, Sha256};

    use crate::channel::{
        anon_pool_pq_leg_message, encode_baggy_pk, ANON_POOL_PQ_PARAMS,
    };
    use dreggference_wire::tab_escrow::MIN_CLAIM_GRACE_SLOTS;

    /// The `OperatorId` every pool-serving worker of these tests is configured with.
    const TEST_WORKER_ED448_ID: [u8; 32] = [0x72; 32];

    /// The payer session of the escrow `passkey`'s spend of `pool_id` opens for `refund_owner`
    /// to `worker`: 100 ticks, expiring 10,000 slots after `slot`, with `payer_pq_root` bound
    /// directly to `passkey`'s per-deposit `Baggy` verifying-key identity (`pq_key_id`).
    fn pool_session(
        program: Address,
        pool_id: [u8; 32],
        passkey: &TestPasskey,
        denomination: u64,
        refund_owner: [u8; 32],
        worker: Address,
        slot: u64,
    ) -> PqTabPayer {
        let nullifier = pool_nullifier(&passkey.nk(&pool_id), &spend_ticket_nonce(&pool_id));
        PqTabPayer::for_pool(
            program,
            pool_id,
            nullifier,
            denomination,
            &Address::new_from_array(refund_owner),
            worker,
            TEST_WORKER_ED448_ID,
            PoolTabTerms {
                pay_root: [0; 32],
                payer_pq_root: passkey.pq_key_id(),
                max_ticks: 100,
                expiry_slot: slot + 10_000,
                claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
                model_id: 1,
            },
            [0x5E; 32],
        )
        .unwrap()
    }

    /// The open request for `session`'s escrow, carrying both the `DRGDEL02` v4 bundle and its
    /// conjunctive `Baggy` (`SHA3_128F`) post-quantum key + signature.
    #[allow(clippy::too_many_arguments)]
    fn open_tab_request(
        pool_id: &[u8; 32],
        bundle_b64: String,
        pq_key: &BaggyPublicKey,
        pq_sig: &[u8],
        session: &PqTabPayer,
        refund_owner_hex: Option<String>,
        current_slot: u64,
        submit_onchain: bool,
    ) -> PoolOpenTabRequest {
        PoolOpenTabRequest {
            pool_id_hex: hex_encode(pool_id),
            bundle_b64,
            pq_key_hex: Some(hex_encode(&encode_baggy_pk(pq_key))),
            pq_signature_b64: Some(BASE64.encode(pq_sig)),
            terms: PoolTabTermsWire::from_terms(&session.pool_terms().unwrap()),
            refund_owner_hex,
            current_slot,
            submit_onchain,
        }
    }

    const TEST_RP_ID: &str = "dregg.example";
    const TEST_ORIGIN: &str = "https://dregg.example";

    struct TestPasskey {
        sk: P256Sk,
        qx: [u8; 32],
        qy: [u8; 32],
        cose: Vec<u8>,
        prf: [u8; 32],
        pq_sk: PqSecretKey,
        pq_pk: BaggyPublicKey,
    }

    impl TestPasskey {
        fn new(seed: u8) -> Self {
            let sk = P256Sk::from_slice(&[seed; 32]).unwrap();
            let pt = sk.verifying_key().to_encoded_point(false);
            let xy = &pt.as_bytes()[1..];
            let qx: [u8; 32] = xy[..32].try_into().unwrap();
            let qy: [u8; 32] = xy[32..].try_into().unwrap();
            let cose = es256_cose_key(&qx, &qy).to_vec();
            let part = |tag: u8| -> [u8; 32] {
                Sha256::digest([b"dreggference test pool pq key".as_slice(), &[tag, seed]].concat())
                    .into()
            };
            let pq_sk = PqSecretKey {
                sk_seed: part(0),
                sk_prf: part(1),
                pk_seed: part(2),
            };
            let pq_pk = baggy_reference_keygen(&ANON_POOL_PQ_PARAMS, &pq_sk).unwrap();
            Self {
                sk,
                qx,
                qy,
                cose,
                prf: [seed ^ 0x5A; 32],
                pq_sk,
                pq_pk,
            }
        }

        fn pq_key_id(&self) -> [u8; 32] {
            BaggyKeyBinding::new(&ANON_POOL_PQ_PARAMS, &self.pq_pk).identity()
        }

        fn nk(&self, pool_id: &[u8; 32]) -> [u8; 32] {
            derive_pool_nullifier_key(&self.prf, pool_id)
        }

        fn id_leaf(&self, pool_id: &[u8; 32]) -> [u8; 32] {
            pool_id_leaf(&self.qx, &self.qy, &self.pq_key_id(), &self.nk(pool_id))
        }

        fn sign_pq_leg(
            &self,
            pool_id: &[u8; 32],
            nullifier: &[u8; 32],
            action_digest: &[u8; 32],
        ) -> Vec<u8> {
            let pq_id = self.pq_key_id();
            let msg = anon_pool_pq_leg_message(pool_id, &pq_id, nullifier, action_digest);
            baggy_reference_sign(&ANON_POOL_PQ_PARAMS, &self.pq_sk, &self.pq_pk, &msg)
                .unwrap()
                .to_wire_bytes()
        }

        #[allow(clippy::too_many_arguments)]
        fn prove_pool_bundle(
            &self,
            pk_chan: [u8; 32],
            epoch: u64,
            scope: ChannelDelegationScope,
            pool_id: [u8; 32],
            pool_root: [u8; 32],
            ticket_nonce: [u8; 32],
            merkle_sibs: Vec<[u8; 32]>,
            merkle_dirs: Vec<bool>,
            seed: [u8; 32],
        ) -> (PoolDelegationBundle, Vec<u8>) {
            let challenge = delegation_challenge(&pk_chan, epoch, &scope);
            let cdj = format!(
                "{{\"type\":\"webauthn.get\",\"challenge\":\"{}\",\"origin\":\"{TEST_ORIGIN}\",\"crossOrigin\":false}}",
                URL_SAFE_NO_PAD.encode(challenge)
            )
            .into_bytes();
            let mut auth_data = Sha256::digest(TEST_RP_ID).to_vec();
            auth_data.extend_from_slice(&[0x05, 0, 0, 0, 1]);
            let prehash = Sha256::digest([auth_data.as_slice(), &Sha256::digest(&cdj)].concat());
            let sig: P256Sig = self.sk.sign_prehash(&prehash).unwrap();
            let rs = sig.to_bytes();
            let assertion = Assertion {
                auth_data,
                client_data_json: cdj,
                cose_key: self.cose.clone(),
                blind: [0u8; 32],
                sig_r: rs[..32].try_into().unwrap(),
                sig_s: rs[32..].try_into().unwrap(),
            };
            let witness = PoolWitness {
                nk: self.nk(&pool_id),
                merkle_sibs,
                merkle_dirs,
            };
            let bundle = PoolDelegationBundle::prove(
                PasskeyProfile::Everyday80,
                DEFAULT_STATEMENT_BASE,
                TEST_RP_ID.as_bytes().to_vec(),
                TEST_ORIGIN.into(),
                true,
                0,
                pk_chan,
                epoch,
                scope,
                pool_id,
                pool_root,
                ticket_nonce,
                self.pq_key_id(),
                &assertion,
                &witness,
                seed,
                None,
            )
            .expect("prove PoolDelegationBundle");
            let pq_sig = self.sign_pq_leg(&pool_id, &bundle.pool.nullifier, &challenge);
            (bundle, pq_sig)
        }
    }

    /// Attester keys for a test pool: this node's worker key and two peers in other vendors.
    fn test_peer_attesters() -> [SigningKey; 2] {
        [
            SigningKey::from_bytes(&[0x61; 32]),
            SigningKey::from_bytes(&[0x62; 32]),
        ]
    }

    const TEST_QUORUM_2_OF_3: PoolQuorumPolicy = PoolQuorumPolicy {
        threshold_k: 2,
        num_attesters: 3,
        max_per_vendor: 1,
    };

    fn test_attesters(worker_kp: &Keypair) -> Vec<PoolAttester> {
        let [a, b] = test_peer_attesters();
        [
            worker_kp.pubkey().to_bytes(),
            a.verifying_key().to_bytes(),
            b.verifying_key().to_bytes(),
        ]
        .into_iter()
        .zip(1..)
        .map(|(key, vendor)| PoolAttester { key, vendor })
        .collect()
    }

    /// A canned HTTP peer answering every request with `body`; with `None` it never accepts, so
    /// a caller connects and then hangs until its own timeout. Returns its base URL.
    fn fake_attest_peer(body: Option<Vec<u8>>) -> String {
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let url = format!("http://{}", listener.local_addr().unwrap());
        thread::spawn(move || {
            let Some(body) = body else {
                let _held = listener;
                loop {
                    thread::sleep(Duration::from_secs(3600));
                }
            };
            for stream in listener.incoming() {
                let Ok(mut stream) = stream else { continue };
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let mut len = 0usize;
                let mut line = String::new();
                while reader.read_line(&mut line).is_ok_and(|n| n > 2) {
                    if let Some(v) = line.to_ascii_lowercase().strip_prefix("content-length:") {
                        len = v.trim().parse().unwrap();
                    }
                    line.clear();
                }
                let mut req = vec![0u8; len];
                let _ = reader.read_exact(&mut req);
                let _ = write!(
                    stream,
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    body.len()
                );
                let _ = stream.write_all(&body);
            }
        });
        url
    }

    fn fake_attestation(pool_id: &[u8; 32], key: &[u8; 32], sig: &[u8; 64]) -> Option<Vec<u8>> {
        Some(
            serde_json::to_vec(&PoolAttestOpenResponse {
                pool_id_hex: hex_encode(pool_id),
                attester_hex: hex_encode(key),
                signature_hex: hex_encode(sig),
            })
            .unwrap(),
        )
    }

    /// A 3-of-6 pool (vendors `[1, 2, 3, 1, 2, 3]`, at most two signers per vendor) whose open
    /// node fans out to two honest attester nodes and six Byzantine peers: a pinned liar with a
    /// corrupted signature, a pinned liar signing another claim, a rogue key, a replay of the open
    /// node's own key, a pinned attester that accepts the connection and never answers, and a
    /// refused port. The open completes from the three honest signatures without waiting for the
    /// hung peer, the submitted quorum passes the on-chain check and the precompile, and the
    /// liars are named.
    #[test]
    fn http_pool_open_hedged_k_of_m_quorum_under_byzantine_peers() {
        let program_id = Address::new_unique();
        let pool_id = [0x4Au8; 32];
        let denomination = 100_000_000u64;
        let depth = ANON_POOL_FAST_DEPTH as u8;
        let weights = tiny_worker_weights();
        let [kp_a, kp_b, kp_c] = [Keypair::new(), Keypair::new(), Keypair::new()];
        let liar_1 = SigningKey::from_bytes(&[0x71; 32]);
        let liar_2 = SigningKey::from_bytes(&[0x72; 32]);
        let hung = SigningKey::from_bytes(&[0x73; 32]);
        let rogue = SigningKey::from_bytes(&[0x74; 32]);
        let quorum = PoolQuorumPolicy {
            threshold_k: 3,
            num_attesters: 6,
            max_per_vendor: 2,
        };
        let attesters: Vec<PoolAttester> = [
            kp_a.pubkey().to_bytes(),
            kp_b.pubkey().to_bytes(),
            kp_c.pubkey().to_bytes(),
            liar_1.verifying_key().to_bytes(),
            liar_2.verifying_key().to_bytes(),
            hung.verifying_key().to_bytes(),
        ]
        .into_iter()
        .zip([1u8, 2, 3, 1, 2, 3])
        .map(|(key, vendor)| PoolAttester { key, vendor })
        .collect();
        let start = |kp: &Keypair, peers: Vec<String>| {
            WorkerHttpServer::start_with_anon_pool(
                "127.0.0.1:0",
                WorkerServerConfig {
                    program_id,
                    model_id: 1,
                    worker_keypair: kp.insecure_clone(),
                    weights: weights.clone(),
                    extra_matrices: Vec::new(),
                    security: SecurityTier::Everyday80,
                    stream_params_override: Some(StreamParams::insecure_test(16)),
                    fee_per_prompt: 1_000,
                    rpc_url: None,
                    cheat_cell: None,
                    ed448_signer: None,
                },
                AnonPoolPolicyConfig {
                    pool_id,
                    depth,
                    denomination,
                    qsag_vault: [0x33; 32],
                    qsag_program_id: None,
                    rp_id: TEST_RP_ID.as_bytes().to_vec(),
                    origin: TEST_ORIGIN.into(),
                    require_uv: true,
                    worker_ed448_id: TEST_WORKER_ED448_ID,
                    min_epoch: 1,
                    quorum,
                    attesters: attesters.clone(),
                    attest_peers: peers,
                    attest_deadline: Duration::from_secs(120),
                    attest_peer_keys: BTreeMap::new(),
                    lookup_table: None,
                },
            )
            .unwrap()
        };
        let srv_b = start(&kp_b, Vec::new());
        let srv_c = start(&kp_c, Vec::new());
        let garbage = [0x5Au8; 64];
        let refused = {
            let l = TcpListener::bind("127.0.0.1:0").unwrap();
            format!("http://{}", l.local_addr().unwrap())
        };
        let liar_1_url = fake_attest_peer(fake_attestation(&pool_id, &attesters[3].key, &garbage));
        let liar_2_url = fake_attest_peer(fake_attestation(
            &pool_id,
            &attesters[4].key,
            &liar_2.sign(b"some other claim").to_bytes(),
        ));
        let rogue_url = fake_attest_peer(fake_attestation(
            &pool_id,
            &rogue.verifying_key().to_bytes(),
            &garbage,
        ));
        let replay_url = fake_attest_peer(fake_attestation(&pool_id, &attesters[0].key, &garbage));
        let hung_url = fake_attest_peer(None);
        let peers = vec![
            liar_1_url.clone(),
            hung_url.clone(),
            rogue_url.clone(),
            srv_b.base_url(),
            liar_2_url.clone(),
            refused.clone(),
            replay_url.clone(),
            srv_c.base_url(),
        ];
        let srv_a = start(&kp_a, peers.clone());

        // Every attester node mirrors the same deposit, so every one knows the root.
        let passkey = TestPasskey::new(0x19);
        let leaf = passkey.id_leaf(&pool_id);
        for srv in [&srv_a, &srv_b, &srv_c] {
            HttpWorkerClient::new(srv.base_url())
                .pool_deposit(&PoolDepositRequest {
                    pool_id_hex: hex_encode(&pool_id),
                    id_leaf_hex: hex_encode(&leaf),
                    amount: denomination,
                    funding_mode: "direct".into(),
                    qsag_spend_ix_b64: None,
                    qsag_profile: None,
                })
                .unwrap();
        }
        let client = HttpWorkerClient::new(srv_a.base_url());
        let proof = client.pool_merkle_proof(&pool_id, 0).unwrap();
        let sibs: Vec<[u8; 32]> = proof
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let pool_root = hex_decode_fixed::<32>(&proof.pool_root_hex).unwrap();
        let spend_nonce = spend_ticket_nonce(&pool_id);
        let pk_chan = SigningKey::from_bytes(&[0x65; 32])
            .verifying_key()
            .to_bytes();
        let refund_owner = [0x66u8; 32];
        let open_slot = 2_222u64;
        let keys = pool_session(
            program_id,
            pool_id,
            &passkey,
            denomination,
            refund_owner,
            kp_a.pubkey(),
            open_slot,
        );
        let channel_pda = keys.tab().to_bytes();
        let (bundle, pq_sig) = passkey.prove_pool_bundle(
            pk_chan,
            1,
            ChannelDelegationScope {
                channel_id: channel_pda,
                spend_cap: denomination,
                expiry_epoch: 10,
            },
            pool_id,
            pool_root,
            spend_nonce,
            sibs,
            proof.merkle_dirs.clone(),
            [0x35; 32],
        );
        let bundle_b64 = BASE64.encode(bundle.to_bytes());

        let t0 = Instant::now();
        let open = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                bundle_b64.clone(),
                &passkey.pq_pk,
                &pq_sig,
                &keys,
                Some(hex_encode(&refund_owner)),
                open_slot + 1,
                true,
            ))
            .unwrap();
        let took = t0.elapsed();
        assert!(
            took < Duration::from_secs(60),
            "open stalled {took:?} on the hung peer"
        );
        assert_eq!(open.tab_hex, hex_encode(&channel_pda));
        let signers: Vec<([u8; 32], [u8; 64])> = open
            .quorum_attestations_hex
            .iter()
            .map(|h| {
                let b = hex_decode_fixed::<96>(h).unwrap();
                (b[..32].try_into().unwrap(), b[32..].try_into().unwrap())
            })
            .collect();
        assert_eq!(signers.len(), 3);
        assert_eq!(signers[0].0, attesters[0].key);
        let mut got_keys: Vec<_> = signers.iter().map(|s| s.0).collect();
        got_keys.sort();
        let mut want_keys = vec![attesters[0].key, attesters[1].key, attesters[2].key];
        want_keys.sort();
        assert_eq!(got_keys, want_keys);
        // Every liar that answered before the quorum completed is named; none is fatal.
        for blamed in &open.blamed_peers {
            assert!(
                [&liar_1_url, &liar_2_url, &rogue_url, &replay_url]
                    .iter()
                    .any(|u| blamed.starts_with(u.as_str())),
                "{blamed}"
            );
        }

        // The quorum is exactly what the open's on-chain check and the precompile accept.
        let open_ix = BASE64.decode(&open.open_tab_ix_data_b64).unwrap();
        let claim = OpenAnonPoolTabArgs::decode(&open_ix[1..]).unwrap().claim;
        let vault = PoolVaultState::new_boxed(
            &pool_id,
            0,
            &quorum,
            &attesters,
            dreggference_wire::ed25519_strict::strict_point,
        )
        .unwrap();
        let pre = encode_verified_open_attestation(&signers, 1).unwrap();
        assert_eq!(
            check_verified_open_attestation(
                &vault,
                &claim,
                &OpenAttestation {
                    ed25519_program_id: &dreggference_wire::protocol::ED25519_PROGRAM_ID,
                    ed25519_ix_data: &pre,
                    open_ix_index: 1,
                    open_ix_data: &open_ix,
                },
                dreggference_wire::ed25519_strict::strict_point,
            )
            .map(|m| m.count_ones()),
            Ok(3)
        );
        for (pk, sig) in &signers {
            VerifyingKey::from_bytes(pk)
                .unwrap()
                .verify_strict(&claim.verified_open_message(), &Signature::from_bytes(sig))
                .unwrap();
        }

        // Classification, straight from the collector: the six Byzantine peers alone never reach
        // a quorum, every liar is blamed, the refused port is unavailable, and only the hung peer
        // is still pending at the deadline.
        let peer_req = PoolAttestOpenRequest {
            pool_id_hex: hex_encode(&pool_id),
            bundle_b64,
            pq_key_hex: Some(hex_encode(&encode_baggy_pk(&passkey.pq_pk))),
            pq_signature_b64: Some(BASE64.encode(&pq_sig)),
            terms: PoolTabTermsWire::from_terms(&keys.pool_terms().unwrap()),
            refund_owner_hex: Some(hex_encode(&refund_owner)),
            current_slot: open_slot + 1,
            worker_hex: hex_encode(&kp_a.pubkey().to_bytes()),
            worker_ed448_id_hex: hex_encode(&TEST_WORKER_ED448_ID),
        };
        let byzantine = [
            liar_1_url.clone(),
            hung_url.clone(),
            rogue_url.clone(),
            liar_2_url.clone(),
            refused.clone(),
            replay_url.clone(),
        ];
        let own = signers[0];
        let t1 = Instant::now();
        let got = collect_quorum_attestations(
            &vault,
            &claim,
            Some(own),
            &byzantine,
            &peer_req,
            Duration::from_secs(2),
        )
        .unwrap();
        assert!(t1.elapsed() >= Duration::from_secs(2));
        assert!(t1.elapsed() < Duration::from_secs(10));
        assert!(!got.is_complete());
        assert_eq!(got.signers, vec![own]);
        let mut blamed: Vec<_> = got.blamed.iter().map(|(u, r)| (u.clone(), *r)).collect();
        blamed.sort_by(|x, y| x.0.cmp(&y.0));
        let mut want = vec![
            (liar_1_url, QuorumReject::BadSignature),
            (liar_2_url, QuorumReject::BadSignature),
            (rogue_url, QuorumReject::NotPinned),
            (replay_url, QuorumReject::Duplicate),
        ];
        want.sort_by(|x, y| x.0.cmp(&y.0));
        assert_eq!(blamed, want);
        assert_eq!(got.unavailable.len(), 1);
        assert_eq!(got.unavailable[0].0, refused);
        assert_eq!(got.pending, vec![hung_url]);

        // With the honest nodes in the list the quorum completes the moment the third valid
        // signature lands, while the hung peer is still pending.
        let mut all = byzantine.to_vec();
        all.push(srv_b.base_url());
        all.push(srv_c.base_url());
        let got = collect_quorum_attestations(
            &vault,
            &claim,
            Some(own),
            &all,
            &peer_req,
            Duration::from_secs(120),
        )
        .unwrap();
        assert!(got.is_complete(), "{}", got.summary());
        assert!(got.pending.contains(&byzantine[1]));
    }

    fn tiny_worker_weights() -> Ptq1MatrixWorker {
        let mut tiles = vec![0x55u8; 128 * 29];
        tiles[128 * 28..].fill(1u8);
        Ptq1MatrixWorker::new_with_k(1, 128, 128)
            .unwrap()
            .with_weight_tiles(tiles)
            .unwrap()
    }

    #[test]
    fn http_anon_pool_d10_deposit_zk_open_channel_inference_and_rejections() {
        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let weights = tiny_worker_weights();
        let pool_id = [0x42u8; 32];
        let denomination = 100_000_000u64;
        let qsag_vault = [0x33u8; 32];
        let depth = ANON_POOL_FAST_DEPTH as u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: weights.clone(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                fee_per_prompt: 1_000,
                rpc_url: None,
                cheat_cell: None,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault,
                qsag_program_id: Some(Address::new_unique()),
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                quorum: TEST_QUORUM_2_OF_3,
                attesters: test_attesters(&worker_kp),
                attest_peers: Vec::new(),
                attest_deadline: Duration::from_secs(5),
                attest_peer_keys: BTreeMap::new(),
                lookup_table: None,
            },
        )
        .unwrap();

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey_1 = TestPasskey::new(0x17);
        let passkey_2 = TestPasskey::new(0x29);

        // 1. Honest direct deposit of user 1's identity leaf over HTTP.
        let leaf_1 = passkey_1.id_leaf(&pool_id);
        let dep_1 = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&leaf_1),
                amount: denomination,
                funding_mode: "direct".into(),
                qsag_spend_ix_b64: None,
                qsag_profile: None,
            })
            .unwrap();
        assert_eq!(dep_1.leaf_index, 0);
        assert_eq!(dep_1.depth, depth);
        assert_eq!(dep_1.denomination, denomination);

        // 2. Second user deposits via `qsag` `SPEND_ATOMIC_1TX` (`Ev80-1TX`, 877 B) funding mode!
        let mut fake_ev80_sig = [0x55u8; QSAG_EV80_SIG_BYTES];
        fake_ev80_sig[..4].copy_from_slice(&1u32.to_le_bytes());
        let mut spend_ix = [0u8; QSAG_EV80_SPEND_IX_BYTES];
        encode_qsag_spend_atomic_1tx(
            QSAG_PROFILE_EV80_1TX,
            denomination,
            &fake_ev80_sig,
            &mut spend_ix,
        )
        .unwrap();
        let dep_2 = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&passkey_2.id_leaf(&pool_id)),
                amount: denomination,
                funding_mode: "qsag_atomic_1tx".into(),
                qsag_spend_ix_b64: Some(BASE64.encode(&spend_ix)),
                qsag_profile: Some(QSAG_PROFILE_EV80_1TX),
            })
            .unwrap();
        assert_eq!(dep_2.leaf_index, 1);

        // 3. Fetch Merkle inclusion proof for leaf 0 over HTTP (`GET /v1/pool/merkle-proof`).
        let proof_resp = client.pool_merkle_proof(&pool_id, 0).unwrap();
        assert_eq!(proof_resp.depth, depth);
        assert_eq!(proof_resp.merkle_sibs_hex.len(), usize::from(depth));
        let sibs: Vec<[u8; 32]> = proof_resp
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let pool_root = hex_decode_fixed::<32>(&proof_resp.pool_root_hex).unwrap();
        let spend_nonce = hex_decode_fixed::<32>(&proof_resp.spend_ticket_nonce_hex).unwrap();
        assert_eq!(spend_nonce, spend_ticket_nonce(&pool_id));
        assert!(verify_merkle_inclusion_with(
            &leaf_1,
            &sibs,
            &proof_resp.merkle_dirs,
            &pool_root,
            blake3_compress_pair,
        ));

        // 4. Prove real D=10 `panzk-passkey` `PoolDelegationBundle` bound to a fresh unlinkable channel.
        let chan_sk = SigningKey::from_bytes(&[0x61; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let refund_owner = [0x62u8; 32];
        let open_slot = 1_234u64;
        let mut keys = pool_session(
            program_id,
            pool_id,
            &passkey_1,
            denomination,
            refund_owner,
            worker_kp.pubkey(),
            open_slot,
        );
        let channel_pda = keys.tab().to_bytes();
        let scope = ChannelDelegationScope {
            channel_id: channel_pda,
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (bundle, pq_sig_1) = passkey_1.prove_pool_bundle(
            pk_chan,
            1,
            scope,
            pool_id,
            pool_root,
            spend_nonce,
            sibs.clone(),
            proof_resp.merkle_dirs.clone(),
            [0x31; 32],
        );
        let bundle_bytes = bundle.to_bytes();
        // Zero secret/linkable depositor bytes on the wire!
        for secret in [
            &passkey_1.qx[..],
            &passkey_1.qy[..],
            &passkey_1.prf[..],
            &passkey_1.nk(&pool_id)[..],
            &leaf_1[..],
        ] {
            assert!(!bundle_bytes.windows(secret.len()).any(|w| w == secret));
        }

        // 4b. Conjunctive PQ custody guard on HTTP `/v1/pool/open-tab`:
        //     - P-256-only request (no pq_signature_b64) -> 403 PqLegMissing (nullifier unspent!)
        //     - Wrong Baggy key (`passkey_2`) -> 403 PqLegBadSignature
        //     - Mismatched `terms.payer_pq_root != bundle.pool.pq_key_id` -> 403 PolicyRejected
        let valid_req = open_tab_request(
            &pool_id,
            BASE64.encode(&bundle_bytes),
            &passkey_1.pq_pk,
            &pq_sig_1,
            &keys,
            Some(hex_encode(&refund_owner)),
            open_slot + 3,
            false,
        );
        let missing_pq_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                pq_signature_b64: None,
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            missing_pq_err.contains("403") && missing_pq_err.contains("PqLegMissing"),
            "expected 403 PqLegMissing for P-256-only open, got: {missing_pq_err}"
        );
        let wrong_pq_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                pq_key_hex: Some(hex_encode(&encode_baggy_pk(&passkey_2.pq_pk))),
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            wrong_pq_err.contains("403") && wrong_pq_err.contains("PqLegBadSignature"),
            "expected 403 PqLegBadSignature for wrong Baggy key, got: {wrong_pq_err}"
        );
        let mut wrong_root_terms = valid_req.terms.clone();
        wrong_root_terms.payer_pq_root_hex = hex_encode(&passkey_2.pq_key_id());
        let wrong_root_err = client
            .pool_open_tab(&PoolOpenTabRequest {
                terms: wrong_root_terms,
                ..valid_req.clone()
            })
            .unwrap_err()
            .to_string();
        assert!(
            wrong_root_err.contains("403") && wrong_root_err.contains("payer_pq_root"),
            "expected 403 payer_pq_root mismatch, got: {wrong_root_err}"
        );

        // 5. Open the unlinkable inference channel over HTTP (`POST /v1/pool/open-tab`).
        let open_resp = client.pool_open_tab(&valid_req).unwrap();
        assert_eq!(open_resp.tab_hex, hex_encode(&channel_pda));
        assert_eq!(
            open_resp.chan_nym_hex,
            hex_encode(&pool_chan_nym(&passkey_1.nk(&pool_id), &channel_pda))
        );
        let want_nullifier = pool_nullifier(&passkey_1.nk(&pool_id), &spend_nonce);
        assert_eq!(open_resp.nullifier_hex, hex_encode(&want_nullifier));
        assert_eq!(open_resp.denomination, denomination);

        let ix_raw = BASE64.decode(&open_resp.open_tab_ix_data_b64).unwrap();
        assert_eq!(ix_raw[0], proto_ix::OPEN_ANON_POOL_TAB);
        let dec_open = OpenAnonPoolTabArgs::decode(&ix_raw[1..]).unwrap();
        // The open carries exactly the compact terms of the payer's session.
        assert_eq!(Some(dec_open.terms), keys.pool_terms());
        assert_eq!(dec_open.refund_owner, refund_owner);
        // The node vouches for the bundle it verified: its signature covers the claim the open
        // instruction carries in place, which the attestation precompile reads.
        let message = BASE64.decode(&open_resp.attestation_message_b64).unwrap();
        assert_eq!(message, dec_open.claim.verified_open_message());
        assert_eq!(&ix_raw[1..1 + message.len()], &message[..]);
        let node_att =
            hex_decode_fixed::<96>(open_resp.node_attestation_hex.as_deref().unwrap()).unwrap();
        assert_eq!(&node_att[..32], &worker_kp.pubkey().to_bytes()[..]);
        let node_vk =
            ed25519_dalek::VerifyingKey::from_bytes(node_att[..32].try_into().unwrap()).unwrap();
        node_vk
            .verify_strict(
                &message,
                &ed25519_dalek::Signature::from_bytes(node_att[32..].try_into().unwrap()),
            )
            .unwrap();
        assert_eq!(dec_open.claim.channel_pda, channel_pda);
        assert_eq!(dec_open.claim.nullifier, want_nullifier);

        let null_rec = srv
            .anon_pool_nullifier(&pool_id, &want_nullifier)
            .expect("PoolNullifierRecord stored");
        assert_eq!(null_rec.channel_pda, channel_pda);
        assert_eq!(null_rec.spent_slot, open_slot + 3);

        // 6. Execute a real `StreamReinsPIRe` `/query` over HTTP billed to the newly opened
        //    unlinkable escrow, and pay for the verified answer in ticks. The escrow's ticks and
        //    receipts carry its pool-derived `payword_id`, not its address.
        assert_ne!(keys.payword_id(), channel_pda);
        let (lp, mask) = client
            .stream_params_for_matrix(0)
            .unwrap()
            .to_layer_and_mask(true)
            .unwrap();
        let int_w = weights.to_int_weight("stream-layer").unwrap();
        let sketch = DirectStreamSketch::build(&lp, &int_w, &SeedSource::OsEntropy).unwrap();
        let s_client = StreamReinsPireClient::new(&lp.params, &lp.seed, 1).unwrap();
        let session_id = "pool-tab-1".to_string();
        client.upload_ksk(&session_id, s_client.upload()).unwrap();
        let amp = lp.x_abs_max().clamp(1, 127) as i8;
        let x: Vec<i8> = (0..weights.k_cols as usize)
            .map(|i| (((i % 7) as i8) - 3).clamp(-amp, amp))
            .collect();
        let (q_bytes, stream_query, pending) = s_client.encrypt(&lp, &x).unwrap();
        let min_slot = open_slot + 3;
        let qresp = client
            .query(&QueryRequest {
                tab_hex: hex_encode(&keys.payword_id()),
                seq: keys.next_seq(),
                fee: 1_000,
                min_slot,
                m_rows: 1,
                query_b64: BASE64.encode(&q_bytes),
                session_id,
                matrix_idx: 0,
            })
            .unwrap();
        let (receipt, stream_resp) = qresp.to_signed().unwrap();
        let ticks = keys
            .accept_stream(&StreamAnswer {
                pending: &pending,
                query: &stream_query,
                lp: &lp,
                mask: &mask,
                sketch: &sketch,
                ksk: s_client.upload(),
                min_slot,
                max_fee: 10_000,
                receipt: &receipt,
                resp: &stream_resp,
            })
            .unwrap();
        // 1,000 lamports owed rounds up to one tick of the 100-tick escrow.
        assert_eq!(ticks.len(), 1);
        let paid = client.pay_tab_tick(&ticks[0]).unwrap();
        assert_eq!((paid.highest_tick, paid.accrued_payout), (1, denomination / 100));

        // 7. Double-spend nullifier rejection (HTTP 409 Conflict + NullifierAlreadySpent):
        //    (a) Exact bundle replay rejected, AND
        //    (b) Freshly proved bundle from the SAME passkey targeting a DIFFERENT escrow
        //        yields the exact same pool-scoped spend nullifier and is ALSO rejected!
        let replay_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&bundle_bytes),
                &passkey_1.pq_pk,
                &pq_sig_1,
                &keys,
                Some(hex_encode(&refund_owner)),
                open_slot + 4,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            replay_err.contains("409") && replay_err.contains("NullifierAlreadySpent"),
            "expected 409 NullifierAlreadySpent on replay, got: {replay_err}"
        );

        let chan_sk_1b = SigningKey::from_bytes(&[0x65; 32]);
        let pk_chan_1b = chan_sk_1b.verifying_key().to_bytes();
        let keys_1b = pool_session(
            program_id,
            pool_id,
            &passkey_1,
            denomination,
            pk_chan_1b,
            worker_kp.pubkey(),
            open_slot + 4,
        );
        let scope_1b = ChannelDelegationScope {
            channel_id: keys_1b.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (double_spend_bundle, double_spend_pq_sig) = passkey_1.prove_pool_bundle(
            pk_chan_1b,
            1,
            scope_1b,
            pool_id,
            pool_root,
            spend_nonce,
            sibs.clone(),
            proof_resp.merkle_dirs.clone(),
            [0x39; 32],
        );
        assert_eq!(double_spend_bundle.pool.nullifier, want_nullifier);
        assert_ne!(double_spend_bundle.pool.chan_nym, bundle.pool.chan_nym);
        let ds_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(double_spend_bundle.to_bytes()),
                &passkey_1.pq_pk,
                &double_spend_pq_sig,
                &keys_1b,
                None,
                open_slot + 5,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            ds_err.contains("409") && ds_err.contains("NullifierAlreadySpent"),
            "expected 409 NullifierAlreadySpent on cross-channel double-spend, got: {ds_err}"
        );

        // 8. `D - 1` depth mismatch rejection (HTTP 400 + DepthMismatch)!
        let d_minus_1 = usize::from(depth) - 1;
        let d_minus_1_sibs = sibs[..d_minus_1].to_vec();
        let d_minus_1_dirs = proof_resp.merkle_dirs[..d_minus_1].to_vec();
        let d_minus_1_root = pool_merkle_root(&leaf_1, &d_minus_1_sibs, &d_minus_1_dirs);
        let chan_sk_2 = SigningKey::from_bytes(&[0x71; 32]);
        let pk_chan_2 = chan_sk_2.verifying_key().to_bytes();
        let keys_2 = pool_session(
            program_id,
            pool_id,
            &passkey_2,
            denomination,
            pk_chan_2,
            worker_kp.pubkey(),
            open_slot + 5,
        );
        let scope_2 = ChannelDelegationScope {
            channel_id: keys_2.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let (bad_depth_bundle, bad_depth_pq_sig) = passkey_2.prove_pool_bundle(
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            pool_merkle_root(&passkey_2.id_leaf(&pool_id), &d_minus_1_sibs, &d_minus_1_dirs),
            spend_nonce,
            d_minus_1_sibs,
            d_minus_1_dirs,
            [0x32; 32],
        );
        let _ = d_minus_1_root;
        let depth_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bad_depth_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &bad_depth_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            depth_err.contains("400") && depth_err.contains("DepthMismatch"),
            "expected 400 DepthMismatch, got: {depth_err}"
        );

        // 9. Unknown Merkle root rejection (HTTP 400 + UnknownRoot)!
        let mut fake_sibs = sibs.clone();
        fake_sibs[0][0] ^= 0xFF;
        let unknown_root =
            pool_merkle_root(&passkey_2.id_leaf(&pool_id), &fake_sibs, &proof_resp.merkle_dirs);
        let (bad_root_bundle, bad_root_pq_sig) = passkey_2.prove_pool_bundle(
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            unknown_root,
            spend_nonce,
            fake_sibs,
            proof_resp.merkle_dirs.clone(),
            [0x33; 32],
        );
        let root_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bad_root_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &bad_root_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            root_err.contains("400") && root_err.contains("UnknownRoot"),
            "expected 400 UnknownRoot, got: {root_err}"
        );

        // 10. Re-delegation ticket_nonce MUST NOT open a new funded channel (HTTP 400 + InvalidSpendTicketNonce)!
        let proof_2 = client.pool_merkle_proof(&pool_id, 1).unwrap();
        let sibs_2: Vec<[u8; 32]> = proof_2
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let redel_nonce = redelegation_ticket_nonce(&pool_id, &scope_2.channel_id, 1);
        let (redel_bundle, redel_pq_sig) = passkey_2.prove_pool_bundle(
            pk_chan_2,
            1,
            scope_2,
            pool_id,
            pool_root,
            redel_nonce,
            sibs_2,
            proof_2.merkle_dirs,
            [0x34; 32],
        );
        let redel_err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(redel_bundle.to_bytes()),
                &passkey_2.pq_pk,
                &redel_pq_sig,
                &keys_2,
                None,
                open_slot + 6,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(
            redel_err.contains("400") && redel_err.contains("InvalidSpendTicketNonce"),
            "expected 400 InvalidSpendTicketNonce, got: {redel_err}"
        );
    }

    #[test]
    fn http_anon_pool_d20_production_depth_deposit_prove_open_and_replay_reject() {
        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x99u8; 32];
        let denomination = 250_000_000u64;
        let depth = ANON_POOL_DEPTH as u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                fee_per_prompt: 1_000,
                rpc_url: None,
                cheat_cell: None,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault: [0u8; 32],
                qsag_program_id: None,
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                quorum: TEST_QUORUM_2_OF_3,
                attesters: test_attesters(&worker_kp),
                attest_peers: Vec::new(),
                attest_deadline: Duration::from_secs(5),
                attest_peer_keys: BTreeMap::new(),
                lookup_table: None,
            },
        )
        .unwrap();

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey = TestPasskey::new(0x41);
        let leaf = passkey.id_leaf(&pool_id);

        let dep = client
            .pool_deposit(&PoolDepositRequest {
                pool_id_hex: hex_encode(&pool_id),
                id_leaf_hex: hex_encode(&leaf),
                amount: denomination,
                funding_mode: "direct".into(),
                qsag_spend_ix_b64: None,
                qsag_profile: None,
            })
            .unwrap();
        assert_eq!(dep.depth, 20);
        assert_eq!(dep.leaf_index, 0);

        let proof_resp = client.pool_merkle_proof(&pool_id, 0).unwrap();
        assert_eq!(proof_resp.merkle_sibs_hex.len(), 20);
        let sibs: Vec<[u8; 32]> = proof_resp
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        let pool_root = hex_decode_fixed::<32>(&proof_resp.pool_root_hex).unwrap();
        let spend_nonce = hex_decode_fixed::<32>(&proof_resp.spend_ticket_nonce_hex).unwrap();

        let chan_sk = SigningKey::from_bytes(&[0x88; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let open_slot = 9_000u64;
        let keys = pool_session(
            program_id,
            pool_id,
            &passkey,
            denomination,
            pk_chan,
            worker_kp.pubkey(),
            open_slot,
        );
        let scope = ChannelDelegationScope {
            channel_id: keys.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 5,
        };
        let (bundle, pq_sig) = passkey.prove_pool_bundle(
            pk_chan,
            1,
            scope,
            pool_id,
            pool_root,
            spend_nonce,
            sibs,
            proof_resp.merkle_dirs,
            [0x44; 32],
        );
        let raw = bundle.to_bytes();
        let open = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&raw),
                &passkey.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 1,
                false,
            ))
            .unwrap();
        assert_eq!(open.tab_hex, hex_encode(keys.tab().as_array()));
        assert_eq!(open.denomination, denomination);
        assert!(open.node_attestation_hex.is_some());

        // Replay must fail closed with 409 NullifierAlreadySpent.
        let err = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(&raw),
                &passkey.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 2,
                false,
            ))
            .unwrap_err()
            .to_string();
        assert!(err.contains("409") && err.contains("NullifierAlreadySpent"));
    }

    #[test]
    fn http_anon_pool_checkpoint_root_survives_fast_ring_eviction_flood() {
        use dreggference_wire::anon_pool::{CHECKPOINT_INTERVAL, RECENT_ROOTS_CAP};

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x58u8; 32];
        let denomination = 50_000_000u64;
        let depth = ANON_POOL_FAST_DEPTH as u8;

        let srv = WorkerHttpServer::start_with_anon_pool(
            "127.0.0.1:0",
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                fee_per_prompt: 1_000,
                rpc_url: None,
                cheat_cell: None,
                ed448_signer: None,
            },
            AnonPoolPolicyConfig {
                pool_id,
                depth,
                denomination,
                qsag_vault: [0u8; 32],
                qsag_program_id: None,
                rp_id: TEST_RP_ID.as_bytes().to_vec(),
                origin: TEST_ORIGIN.into(),
                require_uv: true,
                worker_ed448_id: TEST_WORKER_ED448_ID,
                min_epoch: 1,
                quorum: TEST_QUORUM_2_OF_3,
                attesters: test_attesters(&worker_kp),
                attest_peers: Vec::new(),
                attest_deadline: Duration::from_secs(5),
                attest_peer_keys: BTreeMap::new(),
                lookup_table: None,
            },
        )
        .unwrap();

        let client = HttpWorkerClient::new(srv.base_url());
        let passkey_ckpt = TestPasskey::new(0x52);
        let ckpt_leaf = passkey_ckpt.id_leaf(&pool_id);

        // Deposit 69 leaves (crossing the first 64-deposit checkpoint plus 5 newer leaves).
        let deposit_leaf = |leaf: [u8; 32]| {
            client
                .pool_deposit(&PoolDepositRequest {
                    pool_id_hex: hex_encode(&pool_id),
                    id_leaf_hex: hex_encode(&leaf),
                    amount: denomination,
                    funding_mode: "direct".into(),
                    qsag_spend_ix_b64: None,
                    qsag_profile: None,
                })
                .unwrap()
        };
        for i in 0..(CHECKPOINT_INTERVAL + 5) {
            let leaf = if i == 5 {
                ckpt_leaf
            } else {
                let mut l = [0u8; 32];
                l[..4].copy_from_slice(&(i + 1).to_le_bytes());
                l[31] = 0x7E;
                l
            };
            let dep = deposit_leaf(leaf);
            assert_eq!(dep.leaf_index, i);
        }

        // Leaf 5 is covered by checkpoint 1 (at 64 deposits): `/v1/pool/merkle-proof` must
        // automatically return `checkpoint_root_covering(5)` with a matching historical opening!
        let proof_5 = client.pool_merkle_proof(&pool_id, 5).unwrap();
        assert!(proof_5.is_checkpoint_root);
        let root_5 = hex_decode_fixed::<32>(&proof_5.pool_root_hex).unwrap();
        let ckpt_5 = hex_decode_fixed::<32>(proof_5.checkpoint_root_hex.as_deref().unwrap()).unwrap();
        let head_69 = hex_decode_fixed::<32>(proof_5.current_root_hex.as_deref().unwrap()).unwrap();
        assert_eq!(root_5, ckpt_5);
        assert_ne!(root_5, head_69);
        assert_eq!(
            srv.anon_pool_state(&pool_id)
                .unwrap()
                .checkpoint_root_covering(5),
            Some(root_5)
        );
        let sibs_5: Vec<[u8; 32]> = proof_5
            .merkle_sibs_hex
            .iter()
            .map(|h| hex_decode_fixed::<32>(h).unwrap())
            .collect();
        assert!(verify_merkle_inclusion_with(
            &ckpt_leaf,
            &sibs_5,
            &proof_5.merkle_dirs,
            &root_5,
            blake3_compress_pair,
        ));

        // Leaf 66 is NOT yet under a checkpoint: `/v1/pool/merkle-proof` falls back to fast-ring head.
        let proof_66 = client.pool_merkle_proof(&pool_id, 66).unwrap();
        assert!(!proof_66.is_checkpoint_root);
        assert!(proof_66.checkpoint_root_hex.is_none());
        let root_66 = hex_decode_fixed::<32>(&proof_66.pool_root_hex).unwrap();
        assert_eq!(root_66, head_69);

        // Attacker floods RECENT_ROOTS_CAP + 8 deposits while the browser is proving:
        // the fast ring completely forgets both `head_69` and `root_5`, but `root_5` stays valid
        // in the checkpoint ring!
        for j in 0..(RECENT_ROOTS_CAP as u32 + 8) {
            let mut l = [0u8; 32];
            l[..4].copy_from_slice(&(10_000 + j).to_le_bytes());
            l[31] = 0x9D;
            deposit_leaf(l);
        }
        let pool_after_flood = srv.anon_pool_state(&pool_id).unwrap();
        assert!(
            !pool_after_flood.is_known_root(&head_69),
            "fast-ring head_69 must be evicted after > 224 flood deposits"
        );
        assert!(
            pool_after_flood.is_known_root(&root_5),
            "checkpoint root_5 must survive fast-ring eviction flood"
        );

        // Prover finishes proving against `root_5` and opens over HTTP -> succeeds with node attestation!
        let chan_sk = SigningKey::from_bytes(&[0x73; 32]);
        let pk_chan = chan_sk.verifying_key().to_bytes();
        let open_slot = 5_000u64;
        let keys = pool_session(
            program_id,
            pool_id,
            &passkey_ckpt,
            denomination,
            pk_chan,
            worker_kp.pubkey(),
            open_slot,
        );
        let scope = ChannelDelegationScope {
            channel_id: keys.tab().to_bytes(),
            spend_cap: denomination,
            expiry_epoch: 10,
        };
        let spend_nonce = hex_decode_fixed::<32>(&proof_5.spend_ticket_nonce_hex).unwrap();
        let (bundle, pq_sig) = passkey_ckpt.prove_pool_bundle(
            pk_chan,
            1,
            scope,
            pool_id,
            root_5,
            spend_nonce,
            sibs_5,
            proof_5.merkle_dirs,
            [0x74; 32],
        );
        let open = client
            .pool_open_tab(&open_tab_request(
                &pool_id,
                BASE64.encode(bundle.to_bytes()),
                &passkey_ckpt.pq_pk,
                &pq_sig,
                &keys,
                None,
                open_slot + 1,
                false,
            ))
            .unwrap();
        assert_eq!(open.pool_root_hex, hex_encode(&root_5));
        assert!(open.node_attestation_hex.is_some());
    }

    #[test]
    fn http_keepalive_rejects_smuggling_and_truncated_oom_body() {
        use std::net::TcpListener;

        let check_raw = |raw: &'static [u8]| -> std::io::Result<Option<HttpReq>> {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            let t = thread::spawn(move || {
                let mut client = TcpStream::connect(addr).unwrap();
                client.write_all(raw).unwrap();
                client.shutdown(std::net::Shutdown::Write).unwrap();
            });
            let (stream, _) = listener.accept().unwrap();
            let mut reader = BufReader::new(stream);
            let res = read_http_request_keepalive(&mut reader);
            t.join().unwrap();
            res
        };

        // 1. Transfer-Encoding: chunked is rejected fail-closed (no request smuggling).
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n",
        )
        .unwrap_err();
        assert!(err.to_string().contains("Transfer-Encoding"), "{err}");

        // 2. Conflicting duplicate Content-Length headers are rejected fail-closed.
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nContent-Length: 5\r\nContent-Length: 10\r\n\r\nhello",
        )
        .unwrap_err();
        assert!(err.to_string().contains("Content-Length"), "{err}");

        // 3. Stalled/truncated 32 MiB Content-Length does NOT OOM-preallocate and fails cleanly on EOF.
        let err = check_raw(
            b"POST /info HTTP/1.1\r\nHost: localhost\r\nContent-Length: 33554432\r\n\r\nshort",
        )
        .unwrap_err();
        assert_eq!(err.kind(), std::io::ErrorKind::UnexpectedEof);
    }

    #[test]
    fn quorum_collection_pinned_keys_catch_echoer_and_unpinned_echo_does_not_frame_honest_peer() {
        use dreggference_wire::anon_pool::{PoolAttester, PoolQuorumPolicy, PoolVaultState};

        let pool_id = [0x88u8; 32];
        let sk_a = SigningKey::from_bytes(&[0x11; 32]);
        let sk_b = SigningKey::from_bytes(&[0x22; 32]);
        let sk_c = SigningKey::from_bytes(&[0x33; 32]);
        let pk_a = sk_a.verifying_key().to_bytes();
        let pk_b = sk_b.verifying_key().to_bytes();
        let pk_c = sk_c.verifying_key().to_bytes();
        let attesters = vec![
            PoolAttester { key: pk_a, vendor: 1 },
            PoolAttester { key: pk_b, vendor: 2 },
            PoolAttester { key: pk_c, vendor: 3 },
        ];
        let vault = PoolVaultState::new_boxed(
            &pool_id,
            250,
            &PoolQuorumPolicy {
                threshold_k: 2,
                num_attesters: 3,
                max_per_vendor: 1,
            },
            &attesters,
            dreggference_wire::ed25519_strict::strict_point,
        )
        .unwrap();
        let claim = PoolOpenClaim {
            pool_id,
            depth: 10,
            pool_root: [0x12; 32],
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier: [0x34; 32],
            chan_nym: [0x56; 32],
            channel_pda: [0x78; 32],
            amount: 100_000_000,
        };
        let msg = claim.verified_open_message();
        let sig_b = sk_b.sign(&msg).to_bytes();

        // Spawn two HTTP peers that BOTH serve B's valid signature: peer1 is an echoer (malicious),
        // peer2 is honest B.
        let serve_sig = |resp_body: Vec<u8>, delay_ms: u64| -> String {
            let listener = TcpListener::bind("127.0.0.1:0").unwrap();
            let addr = listener.local_addr().unwrap();
            thread::spawn(move || {
                for _ in 0..2 {
                    let Ok((mut s, _)) = listener.accept() else { break };
                    let mut buf = [0u8; 4096];
                    let _ = s.read(&mut buf);
                    if delay_ms > 0 {
                        thread::sleep(Duration::from_millis(delay_ms));
                    }
                    let hdr = format!(
                        "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                        resp_body.len()
                    );
                    let _ = s.write_all(hdr.as_bytes());
                    let _ = s.write_all(&resp_body);
                }
            });
            format!("http://{addr}")
        };
        let valid_b_json = serde_json::to_vec(&PoolAttestOpenResponse {
            pool_id_hex: hex_encode(&pool_id),
            attester_hex: hex_encode(&pk_b),
            signature_hex: hex_encode(&sig_b),
        })
        .unwrap();
        let echoer_url = serve_sig(valid_b_json.clone(), 0);
        let honest_b_url = serve_sig(valid_b_json, 40);

        let peer_req = PoolAttestOpenRequest {
            pool_id_hex: hex_encode(&pool_id),
            bundle_b64: String::new(),
            pq_key_hex: None,
            pq_signature_b64: None,
            terms: PoolTabTermsWire::from_terms(&PoolTabTerms {
                pay_root: [0xB8; 32],
                payer_pq_root: [0xC9; 32],
                max_ticks: 100,
                expiry_slot: 10_001,
                claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
                model_id: 1,
            }),
            refund_owner_hex: None,
            current_slot: 1,
            worker_hex: hex_encode(&pk_a),
            worker_ed448_id_hex: hex_encode(&TEST_WORKER_ED448_ID),
        };

        // Case 1 (unpinned): echoer races ahead with B's valid sig; honest B arriving second is
        // classified as `surplus`, NEVER framed in `blamed`!
        let unpinned = collect_quorum_attestations(
            &vault,
            &claim,
            None,
            &[echoer_url.clone(), honest_b_url.clone()],
            &peer_req,
            Duration::from_secs(1),
        )
        .unwrap();
        assert!(unpinned.blamed.is_empty(), "honest peer must not be framed: {:?}", unpinned.blamed);
        assert_eq!(unpinned.signers.len(), 1);
        assert_eq!(unpinned.surplus, vec![honest_b_url.clone()]);

        // Case 2 (pinned URL -> pubkey): echoer URL is pinned to C's key, so returning B's key
        // immediately blames `echoer_url` while honest B is accepted!
        let mut pinned_keys = BTreeMap::new();
        pinned_keys.insert(echoer_url.clone(), pk_c);
        pinned_keys.insert(honest_b_url.clone(), pk_b);
        let pinned = collect_quorum_attestations_pinned(
            &vault,
            &claim,
            None,
            &[echoer_url.clone(), honest_b_url.clone()],
            &pinned_keys,
            &peer_req,
            Duration::from_secs(1),
        )
        .unwrap();
        assert_eq!(pinned.blamed, vec![(echoer_url, QuorumReject::NotPinned)]);
        assert_eq!(pinned.signers, vec![(pk_b, sig_b)]);
    }

    #[test]
    fn v0_alt_k5_open_anon_pool_fits_mtu_and_submits_via_rpc() {
        use dreggference_sdk::pool_tab::{
            anon_pool_open_lookup_addresses, encode_address_lookup_table_account,
            ix_open_anon_pool_tab, SOLANA_PACKET_MTU,
        };
        use solana_transaction::versioned::VersionedTransaction;

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let pool_id = [0x99u8; 32];
        let model_id = 7u64;
        let alt_addr = Address::new_unique();
        let lookup_addrs =
            anon_pool_open_lookup_addresses(&program_id, &pool_id, model_id, &worker_kp.pubkey());
        let alt_account_data = encode_address_lookup_table_account(&lookup_addrs);

        let user_sk = SigningKey::from_bytes(&[0x44; 32]);
        let user_pk = user_sk.verifying_key().to_bytes();
        let nullifier = [0xB2u8; 32];
        let session = PqTabPayer::for_pool(
            program_id,
            pool_id,
            nullifier,
            100_000_000,
            &Address::new_from_array(user_pk),
            worker_kp.pubkey(),
            TEST_WORKER_ED448_ID,
            PoolTabTerms {
                pay_root: [0; 32],
                payer_pq_root: [0xC9; 32],
                max_ticks: 100,
                expiry_slot: 10_100,
                claim_grace_slots: MIN_CLAIM_GRACE_SLOTS,
                model_id,
            },
            [0x5E; 32],
        )
        .unwrap();
        let claim = PoolOpenClaim {
            pool_id,
            depth: 20,
            pool_root: [0xA1; 32],
            ticket_nonce: spend_ticket_nonce(&pool_id),
            nullifier,
            chan_nym: [0xC3; 32],
            channel_pda: session.tab().to_bytes(),
            amount: 100_000_000,
        };
        let open_args = OpenAnonPoolTabArgs {
            claim,
            terms: session.pool_terms().unwrap(),
            refund_owner: user_pk,
        };
        let open_ix = ix_open_anon_pool_tab(&program_id, &worker_kp.pubkey(), &worker_kp.pubkey(), &open_args);

        // Build k = 5 distinct attester signatures (exceeds legacy 1,232 B MTU!).
        let msg = claim.verified_open_message();
        let signers: Vec<([u8; 32], [u8; 64])> = (1u8..=5)
            .map(|i| {
                let sk = SigningKey::from_bytes(&[0x70 + i; 32]);
                (sk.verifying_key().to_bytes(), sk.sign(&msg).to_bytes())
            })
            .collect();
        let att_ix = ix_verified_open_attestation(&signers, 1).unwrap();

        // Spin up a minimal local JSON-RPC server validating the submitted v0 ALT transaction!
        let listener = TcpListener::bind("127.0.0.1:0").unwrap();
        let rpc_addr = listener.local_addr().unwrap();
        let captured_wire = Arc::new(Mutex::new(Vec::new()));
        let cap_clone = Arc::clone(&captured_wire);
        let alt_b64 = BASE64.encode(&alt_account_data);
        let mock_bh = Hash::new_from_array([0x5Au8; 32]).to_string();
        let mock_sig = "5v0AltOpenSigMock1111111111111111111111111111111111111111111111111111111111111111111111";
        let rpc_thread = thread::spawn(move || {
            for _ in 0..5 {
                let Ok((mut stream, _)) = listener.accept() else { break };
                let mut reader = BufReader::new(stream.try_clone().unwrap());
                let Ok(Some(req)) = read_http_request_keepalive(&mut reader) else { break };
                let body: JsonValue = serde_json::from_slice(&req.body).unwrap();
                let method = body["method"].as_str().unwrap_or("");
                let result = match method {
                    "getGenesisHash" => json!("DevnetMockGenesisHash11111111111111111111111"),
                    "getAccountInfo" => json!({"value": {"data": [alt_b64, "base64"]}}),
                    "getLatestBlockhash" => json!({"value": {"blockhash": mock_bh, "lastValidBlockHeight": 1000}}),
                    "sendTransaction" => {
                        let tx_b64 = body["params"][0].as_str().unwrap();
                        let raw = BASE64.decode(tx_b64).unwrap();
                        *cap_clone.lock().unwrap() = raw;
                        json!(mock_sig)
                    }
                    "getSignatureStatuses" => json!({"value": [{"confirmationStatus": "confirmed", "err": null}]}),
                    other => panic!("unexpected RPC method {other}"),
                };
                let resp = serde_json::to_vec(&json!({"jsonrpc": "2.0", "id": 1, "result": result})).unwrap();
                let hdr = format!(
                    "HTTP/1.1 200 OK\r\nContent-Type: application/json\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
                    resp.len()
                );
                let _ = stream.write_all(hdr.as_bytes());
                let _ = stream.write_all(&resp);
                if method == "getSignatureStatuses" {
                    break;
                }
            }
        });

        let rpc_url = format!("http://{rpc_addr}");
        let rpc = RpcChainClient::new(&rpc_url).unwrap();
        let sig = submit_v0_open_anon_pool_rpc(
            &rpc_url,
            &rpc,
            &worker_kp,
            att_ix,
            open_ix,
            alt_addr,
        )
        .expect("k=5 v0 ALT open submission must succeed");
        rpc_thread.join().unwrap();
        assert_eq!(sig, mock_sig);

        let wire = captured_wire.lock().unwrap();
        assert!(
            wire.len() <= SOLANA_PACKET_MTU,
            "k=5 v0 ALT wire tx {} B must fit <= {SOLANA_PACKET_MTU} B",
            wire.len()
        );
        let decoded: VersionedTransaction = bincode::deserialize(&wire).unwrap();
        assert!(matches!(decoded.message, solana_message::VersionedMessage::V0(_)));
        println!("k=5 v0 ALT wire tx size: {} B (MTU {SOLANA_PACKET_MTU} B)", wire.len());
    }

    #[test]
    fn worker_http_server_persistent_ed448_signer_enforces_lock_and_restart_anti_equivocation() {
        use dregg_id::ed448::SIGNATURE_LEN;

        let program_id = Address::new_unique();
        let worker_kp = Keypair::new();
        let ed_sk = Ed448SigningKey::from_seed([0x51; 57]);
        let pq_root = [0x6A; 32];
        let dir = tempfile::tempdir().unwrap();
        let journal_path = dir.path().join("http_worker_ed448.log");

        let mk_cfg = || {
            let ed_cfg = WorkerEd448PersistentConfig {
                signing_key: ed_sk.clone(),
                epoch: 7,
                pq_root,
                journal_path: journal_path.clone(),
                max_entries: 16,
            };
            // Verify Debug formatting redacts the secret seed.
            let dbg = format!("{ed_cfg:?}");
            assert!(dbg.contains("<redacted>"));
            assert!(!dbg.contains(&hex_encode(ed_sk.as_seed())));
            WorkerServerConfig {
                program_id,
                model_id: 1,
                worker_keypair: worker_kp.insecure_clone(),
                weights: tiny_worker_weights(),
                extra_matrices: Vec::new(),
                security: SecurityTier::Everyday80,
                stream_params_override: Some(StreamParams::insecure_test(16)),
                fee_per_prompt: 1_000,
                rpc_url: None,
                cheat_cell: None,
                ed448_signer: Some(ed_cfg),
            }
        };

        let srv1 = WorkerHttpServer::start("127.0.0.1:0", mk_cfg()).unwrap();
        assert_eq!(srv1.ed448_verifying_key(), Some(ed_sk.verifying_key()));
        let info = HttpWorkerClient::new(srv1.base_url()).info().unwrap();
        assert_eq!(
            info.ed448_pubkey_hex.as_deref(),
            Some(hex_encode(ed_sk.verifying_key().as_bytes()).as_str())
        );

        // Concurrent server on the exact same journal MUST be blocked via OS flock (`JournalLocked`).
        #[cfg(unix)]
        {
            let err = match WorkerHttpServer::start("127.0.0.1:0", mk_cfg()) {
                Ok(_) => panic!("concurrent server must fail with JournalLocked"),
                Err(e) => e,
            };
            match err {
                NodeError::Io(io_err) => {
                    let inner = io_err
                        .get_ref()
                        .and_then(|e| e.downcast_ref::<WorkerSignerError>());
                    assert_eq!(inner, Some(&WorkerSignerError::JournalLocked));
                }
                other => panic!("expected NodeError::Io(JournalLocked), got {other:?}"),
            }
        }

        // Sign a commitment through srv1, verify idempotence and anti-equivocation.
        let rc = WorkerStreamReceipt {
            channel: [0xC7; 32],
            worker: ed_sk.verifying_key(),
            model_id: 1,
            matrix_idx: 0,
            m_rows: 1,
            seq: 42,
            issued_slot: 10_000,
            query_root: [0x11; 32],
            ksk_root: [0x22; 32],
            y_root: [0x33; 32],
            b_star_root: [0x44; 32],
            fee: 1_000,
            signature: Ed448Signature([0u8; SIGNATURE_LEN]),
            pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
        }
        .sign(&ed_sk);
        let sig1 = srv1.sign_ed448_commitment(&rc).unwrap();
        assert_eq!(srv1.sign_ed448_commitment(&rc).unwrap(), sig1);

        let mut equiv = rc;
        equiv.issued_slot += 1;
        let equiv = equiv.sign(&ed_sk);
        assert_eq!(
            srv1.sign_ed448_commitment(&equiv),
            Err(WorkerSignerError::EquivocationRefused {
                channel: rc.channel,
                seq: rc.seq,
            })
        );

        // Restart server on the same journal: idempotent retry returns cached sig, equivocation stays blocked!
        drop(srv1);
        let srv2 = WorkerHttpServer::start("127.0.0.1:0", mk_cfg()).unwrap();
        assert_eq!(srv2.sign_ed448_commitment(&rc).unwrap(), sig1);
        assert_eq!(
            srv2.sign_ed448_commitment(&equiv),
            Err(WorkerSignerError::EquivocationRefused {
                channel: rc.channel,
                seq: rc.seq,
            })
        );
    }
}
