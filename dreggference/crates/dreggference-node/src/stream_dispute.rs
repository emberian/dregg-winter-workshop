// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Production bridge between 58-bit `dark_pouw::stream_reinspire` and the `Dispute58` fraud court:
//! - Client `QAUTH` query/KSK/slot-freshness authentication (`SignedStreamQueryAuth`),
//! - Worker `StreamReceipt` (`DRGCHN/SRCPT/v1`) signing & honest defense (`SignedStreamReceipt`,
//!   `StreamWorkerDefense`),
//! - Watcher/challenger fault localization, Case A / Case B selection, and 2-round `(Coarse, Fine)`
//!   proof generation (`StreamDisputeChallenger`).

mod packed_replay;
pub use packed_replay::{prepare_packed_bond_cell, replay_packed_capture};

use dark_pouw::bonsai_ternary_pouw::IntWeight;
use dark_pouw::stream_reinspire::{
    extract_h_prime_block_ntt, extract_packed_h_prime_rows_ntt, ksk_upload_dispute58_root,
    ksk_upload_dispute58_tree, BsgsSubringBatchQuery, BsgsSubringConfig, BsgsSubringKskUpload,
    BsgsSubringResponse, BsgsSubringServerLayer, KskUpload, PackedStreamBatchQuery,
    PackedStreamResponse, ScanRecord, StreamParams, StreamQuery, StreamReject, StreamResponse,
};
use dregg_id::ed448::{
    Ed448Signature, Ed448VerifyingKey, Ed448VerifyStatus, ED448_VERIFY_CURSOR_LEN,
    SIGNATURE_LEN as ED448_SIGNATURE_LEN,
};
use dregg_id::node::OperatorId;
use dregg_id::slash::begin_statement_cursor;
use dreggference_sdk::bond_dispute::{bond_dispute_record_pda, ix_open_bond_dispute, ix_stream_receipt_sig};
use dreggference_sdk::pq_receipt::{
    ix_open_mldsa_receipt_job, ix_step_mldsa_receipt_job, ixs_write_mldsa_receipt_job, mldsa_job_pda,
};
use dreggference_sdk::{
    d58_open_statement_message, d58_standalone_pda, dispute58_pda, dispute58_program_pda,
    ed25519_program_address, instructions_sysvar_address, ix_d58_challenger_pick_chunk,
    ix_d58_claim_timeout, ix_d58_close_dispute, ix_d58_open_dispute, ix_d58_open_statement_sig,
    ix_d58_resolve_case_a_step, ix_d58_resolve_case_b_step, ix_d58_select_case_a,
    ix_d58_select_case_b, ix_d58_worker_open_y, ix_d58_worker_post_coarse,
    ix_compute_unit_limit, ix_d58_worker_post_fine, D58OpenDisputeArgs,
};
use dreggference_wire::receipt::{
    ed25519_ix_covers, qauth_message, sha256, stream_attest_message, ManifestProof,
    OpenBondDisputeArgs, OpenBondDisputeArgsRef, StreamReceipt,
};
use dreggference_wire::col_dispute::dispute58::host::{
    build_b58_tree, build_h_mat_tree, build_prefix_coarse_q58, build_prefix_coarse_window_q58,
    build_w_mat_tree_from_ptq1_tiles,
    build_y58_tree, case_a_shifted_step_dots, encode_u64_le_vec, extract_fine_slice_q58,
    find_first_bad_coarse_chunk, find_first_bad_fine_step, read_onchain_coarse_sums,
    read_onchain_fine_sums, sha256v, MerkleTree58,
};
use dreggference_wire::col_dispute::dispute58::{
    addq58, apply_challenger_pick_chunk, apply_claim_timeout, apply_open_b_star,
    apply_resolve_case_a_step, apply_resolve_case_b_step,
    apply_select_case, apply_worker_open_y, apply_worker_post_coarse, apply_worker_post_fine,
    check_state_magic, decode_packed_m_rows, ed25519_y_is_canonical, encode_packed_m_rows,
    eval_case_a_sub16, eval_case_b_sub16,
    extract_open_ed25519_sig, global_picked_chunk, init_dispute_state, off, op as d58_op,
    open_statement_body,
    open_statement_message, read_case_a_shift, reduce_q58_i128, remap_case_a_subring_chunk16,
    standalone_open_seed_digest, subq58, tree_depth, verify_b_star_opening, CaseASubringShift,
    CaseKind, Dispute58Error, Dispute58Status, FaultKind, OpenDisputeParams, ScaleMode,
    DISPUTE58_CLOSED_MAGIC, DISPUTE58_STATE_LEN, DISPUTE58_TOMBSTONE_LEN, FINE_STEPS,
    OPEN_STMT_BODY_LEN, OPEN_STMT_MSG_LEN, PACKED58_SUB16_BYTES, ROUND_TIMEOUT_SLOTS, SUB_CHUNK,
    WORKER_ROUND_TIMEOUT_SLOTS,
};
use dreggference_wire::col_dispute::{PTQ1_BLOCK_BYTES, TILE};
use dreggference_wire::pq_receipt::{job as pq_job, job_state as pq_job_state, PqAttestation, MAX_STEP_ROWS};

use crate::chain::{ChainClient, ChainError};
use crate::receipt_pq::ReceiptPqKey;
use crate::worker_ed448::AttestedFraudProof;
use dreggference_wire::ed448_slash::{
    computational_fraud_digest, host_sha256, DEFAULT_STEP_UNITS,
};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};
use serde::{Deserialize, Serialize};
use solana_address::Address;
use solana_instruction::{AccountMeta, Instruction};
use solana_keypair::Keypair;
use solana_message::Message;
use solana_signer::Signer as SolSigner;
use solana_system_interface::program as system_program;
use solana_transaction::Transaction;

/// Canonical Solana legacy packet MTU ceiling enforced on every `Dispute58` court transaction.
pub const DISPUTE58_LEGACY_TX_MTU: usize = 1232;

/// Standalone `Dispute58` (`DRGD58OP1`) court-open transaction ceiling (`<= 1,198 B`), strictly
/// inside [`DISPUTE58_LEGACY_TX_MTU`] even at worst-case matrix depth.
pub const DISPUTE58_STANDALONE_PROOF_MAX_BYTES: usize = 1_198;

/// Wire size of a serialized [`SignedStreamQueryAuth`] (`216 B`).
pub const SIGNED_QAUTH_WIRE_BYTES: usize = 32 + 8 + 32 + 32 + 8 + 8 + 32 + 64;

/// Wire size of a serialized [`SignedStreamReceipt`]
/// (`4,028 B = 232 B receipt + 64 B Ed25519 sig + 3,732 B ML-DSA-44 key and sig`).
pub const SIGNED_STREAM_RECEIPT_WIRE_BYTES: usize = StreamReceipt::LEN + 64 + PqAttestation::LEN;

/// Client-signed `DRGCHN/QAUTH/v1` pre-execution authorization binding `(channel, seq, query_root,
/// ksk_root, min_slot, fee)` before the worker computes or issues a `StreamReceipt`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedStreamQueryAuth {
    pub channel: [u8; 32],
    pub seq: u64,
    pub query_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub min_slot: u64,
    pub fee: u64,
    pub client_pubkey: [u8; 32],
    pub signature: [u8; 64],
}

impl SignedStreamQueryAuth {
    pub fn sign(
        channel: [u8; 32],
        seq: u64,
        query: &StreamQuery,
        upload: &[KskUpload],
        min_slot: u64,
        fee: u64,
        client_sk: &SigningKey,
    ) -> Result<Self, String> {
        let query_root = query
            .dispute58_query_root()
            .ok_or_else(|| "failed to build Dispute58 query_root".to_string())?;
        let ksk_root = ksk_upload_dispute58_root(upload)
            .ok_or_else(|| "failed to build Dispute58 ksk_root".to_string())?;
        Ok(Self::sign_roots(
            channel,
            seq,
            query_root,
            ksk_root,
            min_slot,
            fee,
            client_sk,
        ))
    }

    /// Sign a canonical `DRGCHN/QAUTH/v1` directly over precomputed `(query_root, ksk_root)`
    /// (shared by direct, packed, and BSGS subring query authentications).
    pub fn sign_roots(
        channel: [u8; 32],
        seq: u64,
        query_root: [u8; 32],
        ksk_root: [u8; 32],
        min_slot: u64,
        fee: u64,
        client_sk: &SigningKey,
    ) -> Self {
        let msg = qauth_message(&channel, seq, &query_root, &ksk_root, min_slot, fee);
        let client_pubkey = client_sk.verifying_key().to_bytes();
        let signature = client_sk.sign(&msg).to_bytes();
        Self {
            channel,
            seq,
            query_root,
            ksk_root,
            min_slot,
            fee,
            client_pubkey,
            signature,
        }
    }

    pub fn message(&self) -> [u8; dreggference_wire::receipt::QAUTH_MESSAGE_LEN] {
        qauth_message(
            &self.channel,
            self.seq,
            &self.query_root,
            &self.ksk_root,
            self.min_slot,
            self.fee,
        )
    }

    pub fn verify(&self) -> bool {
        let Ok(vk) = VerifyingKey::from_bytes(&self.client_pubkey) else {
            return false;
        };
        vk.verify_strict(&self.message(), &Signature::from_bytes(&self.signature))
            .is_ok()
    }

    pub fn to_bytes(&self) -> [u8; SIGNED_QAUTH_WIRE_BYTES] {
        let mut out = [0u8; SIGNED_QAUTH_WIRE_BYTES];
        out[0..32].copy_from_slice(&self.channel);
        out[32..40].copy_from_slice(&self.seq.to_le_bytes());
        out[40..72].copy_from_slice(&self.query_root);
        out[72..104].copy_from_slice(&self.ksk_root);
        out[104..112].copy_from_slice(&self.min_slot.to_le_bytes());
        out[112..120].copy_from_slice(&self.fee.to_le_bytes());
        out[120..152].copy_from_slice(&self.client_pubkey);
        out[152..216].copy_from_slice(&self.signature);
        out
    }

    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != SIGNED_QAUTH_WIRE_BYTES {
            return None;
        }
        Some(Self {
            channel: src[0..32].try_into().ok()?,
            seq: u64::from_le_bytes(src[32..40].try_into().ok()?),
            query_root: src[40..72].try_into().ok()?,
            ksk_root: src[72..104].try_into().ok()?,
            min_slot: u64::from_le_bytes(src[104..112].try_into().ok()?),
            fee: u64::from_le_bytes(src[112..120].try_into().ok()?),
            client_pubkey: src[120..152].try_into().ok()?,
            signature: src[152..216].try_into().ok()?,
        })
    }
}

/// Worker-signed canonical 58-bit `StreamReceipt`: `DRGCHN/SATTS/v1 || digest(DRGCHN/SRCPT/v1 || encode)`
/// signed with the operator's Ed25519 key and with its pinned `ML-DSA-44` key. `OPEN_BOND_DISPUTE`
/// checks both, so the receipt is only slashable with both signatures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedStreamReceipt {
    pub receipt: StreamReceipt,
    pub worker_sig: [u8; 64],
    pub pq: PqAttestation,
}

impl SignedStreamReceipt {
    /// [`Self::sign_with`] under the `ML-DSA-44` key derived from `worker_sk`'s seed.
    pub fn sign(receipt: StreamReceipt, worker_sk: &SigningKey) -> Self {
        Self::sign_with(receipt, worker_sk, &ReceiptPqKey::from_ed25519(worker_sk))
    }

    pub fn sign_with(receipt: StreamReceipt, worker_sk: &SigningKey, pq_key: &ReceiptPqKey) -> Self {
        let digest = receipt.digest(sha256);
        let worker_sig = worker_sk.sign(&stream_attest_message(&digest)).to_bytes();
        Self {
            receipt,
            worker_sig,
            pq: pq_key.attest(&digest),
        }
    }

    pub fn digest(&self) -> [u8; 32] {
        self.receipt.digest(sha256)
    }

    /// Both the Ed25519 and the `ML-DSA-44` signature verify. On chain, the `ML-DSA-44` key must
    /// also be the operator's pinned one.
    pub fn verify_worker_sig(&self) -> bool {
        let Ok(vk) = VerifyingKey::from_bytes(&self.receipt.worker) else {
            return false;
        };
        let digest = self.digest();
        vk.verify_strict(&stream_attest_message(&digest), &Signature::from_bytes(&self.worker_sig))
            .is_ok()
            && self.pq.verify(&digest)
    }

    /// Strict client-side acceptance gate before paying or decrypting: verifies worker signature,
    /// client `QAUTH` binding (`query_root`, `ksk_root`, `min_slot`), distinct non-zero
    /// `y_root`/`b_star_root`, slot freshness, and exact `b_star_root` parity with `resp`.
    pub fn verify_against_client_auth(
        &self,
        auth: &SignedStreamQueryAuth,
        resp: &StreamResponse,
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), &'static str> {
        if !self.verify_worker_sig() {
            return Err("invalid worker Ed25519 signature on StreamReceipt");
        }
        if !auth.verify() {
            return Err("invalid client QAUTH signature");
        }
        if self.receipt.tab != auth.channel
            || self.receipt.seq != auth.seq
            || self.receipt.fee != auth.fee
        {
            return Err("StreamReceipt metadata does not match client QAUTH");
        }
        self.receipt.verify_client_acceptance(
            &auth.query_root,
            &auth.ksk_root,
            auth.min_slot,
            observed_slot,
            max_skew,
        )?;
        let expected_b_root = resp
            .dispute58_b_star_root()
            .ok_or("non-canonical or empty StreamResponse b*")?;
        if self.receipt.b_star_root != expected_b_root {
            return Err("StreamReceipt b_star_root does not match StreamResponse b*");
        }
        Ok(())
    }

    pub fn to_bytes(&self) -> [u8; SIGNED_STREAM_RECEIPT_WIRE_BYTES] {
        let mut out = [0u8; SIGNED_STREAM_RECEIPT_WIRE_BYTES];
        out[..StreamReceipt::LEN].copy_from_slice(&self.receipt.encode());
        out[StreamReceipt::LEN..StreamReceipt::LEN + 64].copy_from_slice(&self.worker_sig);
        self.pq.write(&mut out[StreamReceipt::LEN + 64..]);
        out
    }

    pub fn from_bytes(src: &[u8]) -> Option<Self> {
        if src.len() != SIGNED_STREAM_RECEIPT_WIRE_BYTES {
            return None;
        }
        let receipt = StreamReceipt::decode(&src[..StreamReceipt::LEN])?;
        let worker_sig: [u8; 64] = src[StreamReceipt::LEN..StreamReceipt::LEN + 64].try_into().ok()?;
        Some(Self {
            receipt,
            worker_sig,
            pq: PqAttestation::read(&src[StreamReceipt::LEN + 64..])?,
        })
    }
}

/// Worker-side defense bundle retained for the challenge window so an honest worker can answer
/// `OP_WORKER_OPEN_Y`, `OP_WORKER_POST_COARSE`, and `OP_WORKER_POST_FINE` in `1` tx each.
#[derive(Clone, Debug)]
pub struct StreamWorkerDefense {
    pub m_rows: usize,
    pub dim_k: usize,
    pub dim_n: usize,
    pub query_b: Vec<i64>,
    pub ksk_rows: Vec<Vec<u64>>,
    pub y_row_major: Vec<u64>,
    pub y_tree: MerkleTree58,
}

impl StreamWorkerDefense {
    /// Build `OP_WORKER_OPEN_Y` args (`y_val_le8 || y_path`) for disputed cell `(row_t, col_j)`.
    pub fn open_y_args(&self, row_t: usize, col_j: usize) -> Option<(u64, Vec<u8>)> {
        if row_t >= self.m_rows || col_j >= self.dim_n {
            return None;
        }
        let cell_idx = row_t * self.dim_n + col_j;
        let y_val = self.y_row_major[cell_idx];
        let mut args = Vec::with_capacity(8 + self.y_tree.depth * 32);
        args.extend_from_slice(&y_val.to_le_bytes());
        args.extend_from_slice(&self.y_tree.prove_bytes(cell_idx));
        Some((y_val, args))
    }

    pub fn case_b_dots(
        &self,
        row_t: usize,
        w_col: &[[u8; PTQ1_BLOCK_BYTES]],
        scale_mode: ScaleMode,
        scale_shift_s: i8,
    ) -> Option<Vec<u64>> {
        eval_case_b_column_dots(
            &self.query_b,
            self.dim_k,
            row_t,
            w_col,
            scale_mode,
            scale_shift_s,
        )
    }

    pub fn case_a_dots(&self, row_t: usize, h_row: &[u64]) -> Option<Vec<u64>> {
        let ksk_row = self.ksk_rows.get(row_t)?;
        eval_case_a_column_dots(h_row, ksk_row)
    }

    /// Build `(full_prefix, coarse_sums, encoded_args)` for `OP_WORKER_POST_COARSE`.
    pub fn post_coarse_args(dots: &[u64]) -> (Vec<u64>, Vec<u64>, Vec<u8>) {
        let (prefix, coarse) = build_prefix_coarse_q58(dots);
        let bytes = encode_u64_le_vec(&coarse);
        (prefix, coarse, bytes)
    }

    /// Build `(fine_sums, encoded_args)` for `OP_WORKER_POST_FINE` on chunk `c_star`.
    pub fn post_fine_args(prefix: &[u64], total_steps: usize, c_star: usize) -> (Vec<u64>, Vec<u8>) {
        let fine = extract_fine_slice_q58(prefix, total_steps, c_star);
        let bytes = encode_u64_le_vec(&fine);
        (fine, bytes)
    }
}

/// Build an honest [`StreamWorkerDefense`] for a BSGS subring slice execution so `CourtWatcher`
/// can automatically defend both Case B and shifted Case A disputes against BSGS receipts.
pub fn build_bsgs_stream_defense(
    query: &BsgsSubringBatchQuery,
    ksk: &BsgsSubringKskUpload,
    dim_n: usize,
    y_row_major: Vec<u64>,
    y_tree: MerkleTree58,
) -> Result<StreamWorkerDefense, String> {
    if query.active_rows == 0 || query.k == 0 || dim_n == 0 {
        return Err("invalid BSGS defense dimensions".into());
    }
    if query.b_packed.len() != query.active_rows * query.k
        || y_row_major.len() != query.active_rows * dim_n
    {
        return Err("BSGS defense slice length mismatch".into());
    }
    Ok(StreamWorkerDefense {
        m_rows: query.active_rows,
        dim_k: query.k,
        dim_n,
        query_b: query.b_packed.clone(),
        ksk_rows: vec![ksk.flatten_polys()],
        y_row_major,
        y_tree,
    })
}

/// Produce a canonical signed 58-bit `StreamReceipt` and honest `StreamWorkerDefense` directly
/// from a real `dark_pouw::stream_reinspire` execution `(query, upload, resp, y_row_major)`.
#[allow(clippy::too_many_arguments)]
pub fn produce_signed_stream_receipt(
    channel: [u8; 32],
    model_id: u64,
    matrix_idx: u32,
    seq: u64,
    issued_slot: u64,
    fee: u64,
    query: &StreamQuery,
    upload: &[KskUpload],
    resp: &StreamResponse,
    y_row_major: &[u64],
    worker_sk: &SigningKey,
    pq_key: &ReceiptPqKey,
) -> Result<(SignedStreamReceipt, StreamWorkerDefense), String> {
    let (receipt, defense) = build_stream_receipt_and_defense(
        channel,
        model_id,
        matrix_idx,
        seq,
        issued_slot,
        fee,
        query,
        upload,
        resp,
        y_row_major,
        worker_sk.verifying_key().to_bytes(),
    )?;
    Ok((SignedStreamReceipt::sign_with(receipt, worker_sk, pq_key), defense))
}

/// The unsigned canonical 58-bit `StreamReceipt` naming Ed25519 key `worker`, and the honest
/// `StreamWorkerDefense`, of a real `dark_pouw::stream_reinspire` execution.
#[allow(clippy::too_many_arguments)]
pub fn build_stream_receipt_and_defense(
    channel: [u8; 32],
    model_id: u64,
    matrix_idx: u32,
    seq: u64,
    issued_slot: u64,
    fee: u64,
    query: &StreamQuery,
    upload: &[KskUpload],
    resp: &StreamResponse,
    y_row_major: &[u64],
    worker: [u8; 32],
) -> Result<(StreamReceipt, StreamWorkerDefense), String> {
    if query.rows == 0
        || query.rows != upload.len()
        || query.rows != resp.rows
        || y_row_major.len() != resp.rows * resp.n_cols
    {
        return Err("StreamReceipt shape mismatch".into());
    }
    let query_root = query
        .dispute58_query_root()
        .ok_or_else(|| "non-canonical query residues".to_string())?;
    let ksk_root = ksk_upload_dispute58_root(upload)
        .ok_or_else(|| "non-canonical KSK residues".to_string())?;
    let y_tree = build_y58_tree(y_row_major)
        .ok_or_else(|| "non-canonical Y residues".to_string())?;
    let b_star_tree = build_b58_tree(&resp.b_star)
        .ok_or_else(|| "non-canonical b* residues".to_string())?;
    let receipt = StreamReceipt {
        tab: channel,
        worker,
        model_id,
        matrix_idx,
        m_rows: query.rows as u32,
        seq,
        issued_slot,
        query_root,
        ksk_root,
        y_root: y_tree.root(),
        b_star_root: b_star_tree.root(),
        fee,
    };
    let defense = StreamWorkerDefense {
        m_rows: query.rows,
        dim_k: query.k,
        dim_n: resp.n_cols,
        query_b: query.b.clone(),
        ksk_rows: upload.iter().map(KskUpload::flatten_gadget_major).collect(),
        y_row_major: y_row_major.to_vec(),
        y_tree,
    };
    Ok((receipt, defense))
}

/// Produce an off-chain Ed448 [`crate::worker_ed448::WorkerStreamReceipt`] (`371 B`) and matching
/// [`StreamWorkerDefense`] over canonical 58-bit `(query_root, ksk_root, y_root, b_star_root)`
/// Merkle trees (mirroring `dark-pouw/dark-pouw-worker.cpp`).
#[allow(clippy::too_many_arguments)]
pub fn produce_worker_ed448_stream_receipt(
    channel: [u8; 32],
    model_id: u64,
    matrix_idx: u32,
    seq: u64,
    issued_slot: u64,
    fee: u64,
    query: &StreamQuery,
    upload: &[KskUpload],
    resp: &StreamResponse,
    y_row_major: &[u64],
    worker_sk: &dregg_id::ed448::Ed448SigningKey,
) -> Result<(crate::worker_ed448::WorkerStreamReceipt, StreamWorkerDefense), String> {
    if query.rows == 0
        || query.rows != upload.len()
        || query.rows != resp.rows
        || y_row_major.len() != resp.rows * resp.n_cols
    {
        return Err("WorkerStreamReceipt shape mismatch".into());
    }
    let query_root = query
        .dispute58_query_root()
        .ok_or_else(|| "non-canonical query residues".to_string())?;
    let ksk_root = ksk_upload_dispute58_root(upload)
        .ok_or_else(|| "non-canonical KSK residues".to_string())?;
    let y_tree = build_y58_tree(y_row_major)
        .ok_or_else(|| "non-canonical Y residues".to_string())?;
    let b_star_tree = build_b58_tree(&resp.b_star)
        .ok_or_else(|| "non-canonical b* residues".to_string())?;
    let signed = crate::worker_ed448::WorkerStreamReceipt {
        channel,
        worker: worker_sk.verifying_key(),
        model_id,
        matrix_idx,
        m_rows: query.rows as u32,
        seq,
        issued_slot,
        query_root,
        ksk_root,
        y_root: y_tree.root(),
        b_star_root: b_star_tree.root(),
        fee,
        signature: dregg_id::ed448::Ed448Signature([0u8; dregg_id::ed448::SIGNATURE_LEN]),
        pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
    }
    .sign(worker_sk);
    let defense = StreamWorkerDefense {
        m_rows: query.rows,
        dim_k: query.k,
        dim_n: resp.n_cols,
        query_b: query.b.clone(),
        ksk_rows: upload.iter().map(KskUpload::flatten_gadget_major).collect(),
        y_row_major: y_row_major.to_vec(),
        y_tree,
    };
    Ok((signed, defense))
}

/// Convenience wrapper taking a `ScanRecord` directly from `StreamServerLayer::respond` /
/// `StreamReinsPireServer::respond`.
#[allow(clippy::too_many_arguments)]
pub fn produce_signed_stream_receipt_from_scan(
    channel: [u8; 32],
    model_id: u64,
    matrix_idx: u32,
    seq: u64,
    issued_slot: u64,
    fee: u64,
    query: &StreamQuery,
    upload: &[KskUpload],
    resp: &StreamResponse,
    scan: &ScanRecord,
    worker_sk: &SigningKey,
    pq_key: &ReceiptPqKey,
) -> Result<(SignedStreamReceipt, StreamWorkerDefense), String> {
    produce_signed_stream_receipt(
        channel,
        model_id,
        matrix_idx,
        seq,
        issued_slot,
        fee,
        query,
        upload,
        resp,
        scan.y(),
        worker_sk,
        pq_key,
    )
}

/// Exact `Dispute58` Case B step dot products for row `row_t` against packed `28 B` column blocks.
pub fn eval_case_b_column_dots(
    query_b: &[i64],
    dim_k: usize,
    row_t: usize,
    w_col: &[[u8; PTQ1_BLOCK_BYTES]],
    scale_mode: ScaleMode,
    scale_shift_s: i8,
) -> Option<Vec<u64>> {
    if dim_k == 0 || dim_k % TILE != 0 || w_col.len() != dim_k / TILE {
        return None;
    }
    let row_start = row_t.checked_mul(dim_k)?;
    let row_slice = query_b.get(row_start..row_start + dim_k)?;
    let steps = dim_k / SUB_CHUNK;
    let mut dots = Vec::with_capacity(steps);
    for s in 0..steps {
        let mut b_sub = [0u64; SUB_CHUNK];
        for i in 0..SUB_CHUNK {
            b_sub[i] = reduce_q58_i128(row_slice[s * SUB_CHUNK + i] as i128);
        }
        let g = s / (TILE / SUB_CHUNK);
        let sub_in_block = s % (TILE / SUB_CHUNK);
        dots.push(eval_case_b_sub16(
            &b_sub,
            &w_col[g],
            sub_in_block,
            scale_mode,
            scale_shift_s,
        )?);
    }
    Some(dots)
}

/// Exact `Dispute58` Case A step dot products `<h_row, ksk_row>` in chunks of `S = 16`.
pub fn eval_case_a_column_dots(h_row: &[u64], ksk_row: &[u64]) -> Option<Vec<u64>> {
    if h_row.is_empty() || h_row.len() != ksk_row.len() || h_row.len() % SUB_CHUNK != 0 {
        return None;
    }
    let steps = h_row.len() / SUB_CHUNK;
    let mut dots = Vec::with_capacity(steps);
    for s in 0..steps {
        let h_sub: [u64; SUB_CHUNK] = h_row[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().ok()?;
        let k_sub: [u64; SUB_CHUNK] = ksk_row[s * SUB_CHUNK..(s + 1) * SUB_CHUNK].try_into().ok()?;
        dots.push(eval_case_a_sub16(&h_sub, &k_sub));
    }
    Some(dots)
}

/// Public model commitments for a single matrix (`W` column tree + `H'_W` column tree) used by
/// both registrars (`RegisterStreamModelArgs`) and watchers (`StreamDisputeChallenger`).
#[derive(Clone, Debug)]
pub struct StreamModelCommitments {
    pub dim_k: usize,
    pub dim_n: usize,
    pub case_a_len: usize,
    pub scale_mode: ScaleMode,
    pub scale_shift_s: i8,
    pub w_mat_tree: MerkleTree58,
    pub w_col_trees: Vec<MerkleTree58>,
    pub w_col_blocks: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
    pub h_mat_tree: MerkleTree58,
    pub h_col_trees: Vec<MerkleTree58>,
    pub h_col_chunks: Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>,
    pub h_cols: Vec<Vec<u64>>,
}

impl StreamModelCommitments {
    /// Build canonical `Dispute58` `W` (`ColMaxNorm7Int`) and `H'_W` 2-level Merkle trees from
    /// `.ptq1` tile bytes and extracted `H'_W` column rows (`N` rows of `ell * n` residues).
    pub fn from_ptq1_and_h_cols(
        ptq1_tiles: &[u8],
        dim_k: usize,
        dim_n: usize,
        h_cols: Vec<Vec<u64>>,
    ) -> Result<Self, String> {
        let (w_mat_tree, w_col_trees, w_col_blocks) =
            build_w_mat_tree_from_ptq1_tiles(ptq1_tiles, dim_k, dim_n, true)
                .ok_or_else(|| "failed to build Dispute58 W matrix tree".to_string())?;
        if h_cols.len() != dim_n || h_cols.is_empty() {
            return Err("H'_W row count must equal dim_n".into());
        }
        let case_a_len = h_cols[0].len();
        let (h_mat_tree, h_col_trees, h_col_chunks) = build_h_mat_tree(&h_cols)
            .ok_or_else(|| "failed to build Dispute58 H'_W matrix tree".to_string())?;
        let (scale_mode, scale_shift_s) = (ScaleMode::ColMaxNorm7Int, 0);
        // Every committed block must decode to a scale the court can evaluate.
        dreggference_wire::col_dispute::dispute58::validate_block_scales(
            w_col_blocks.iter().flatten(),
            scale_mode,
            scale_shift_s,
        )
        .map_err(|e| format!("model commitment has an unjudgeable block scale: {e:?}"))?;
        Ok(Self {
            dim_k,
            dim_n,
            case_a_len,
            scale_mode,
            scale_shift_s,
            w_mat_tree,
            w_col_trees,
            w_col_blocks,
            h_mat_tree,
            h_col_trees,
            h_col_chunks,
            h_cols,
        })
    }

    pub fn w_mat_root(&self) -> [u8; 32] {
        self.w_mat_tree.root()
    }

    pub fn h_mat_root(&self) -> [u8; 32] {
        self.h_mat_tree.root()
    }

    /// Extract all `iw.n` rows of the linear packing operator `H'_W` across every column block
    /// `jb in 0..params.blocks(iw.n)` via blockwise NTT (`extract_h_prime_block_ntt`).
    pub fn extract_all_h_prime_rows_ntt(
        params: &StreamParams,
        crs: &[u8; 32],
        layer_id: u64,
        iw: &IntWeight,
    ) -> Result<Vec<Vec<u64>>, String> {
        let blocks = params.blocks(iw.n);
        let mut h_cols = Vec::with_capacity(iw.n);
        for jb in 0..blocks {
            let mut blk = extract_h_prime_block_ntt(params, crs, layer_id, iw, jb)
                .map_err(|e| format!("extract_h_prime_block_ntt(jb={jb}): {e:?}"))?;
            let live = (iw.n - jb * params.n).min(params.n);
            blk.truncate(live);
            h_cols.extend(blk);
        }
        if h_cols.len() != iw.n {
            return Err(format!(
                "extracted {} H'_W rows != dim_n {}",
                h_cols.len(),
                iw.n
            ));
        }
        Ok(h_cols)
    }

    /// Build canonical `Dispute58` `(W, H'_W)` commitments directly from a Bonsai `PTQ1_0`
    /// tensor's raw GGUF blocks (`raw_gguf_blocks`) and its matching `ColMaxNorm7` `IntWeight`.
    pub fn from_bonsai_ptq1(
        raw_gguf_blocks: &[u8],
        dim_k: usize,
        dim_n: usize,
        iw: &IntWeight,
        params: &StreamParams,
        crs: &[u8; 32],
        layer_id: u64,
    ) -> Result<Self, String> {
        if iw.k != dim_k || iw.n != dim_n {
            return Err(format!(
                "IntWeight shape {}x{} != expected {dim_k}x{dim_n}",
                iw.k, iw.n
            ));
        }
        let (ptq1_tiles, _stats) =
            crate::gguf_import::transcode_tensor(raw_gguf_blocks, dim_k, dim_n)
                .map_err(|e| format!("transcode_tensor for Dispute58: {e}"))?;
        let h_cols = Self::extract_all_h_prime_rows_ntt(params, crs, layer_id, iw)?;
        Self::from_ptq1_and_h_cols(&ptq1_tiles, dim_k, dim_n, h_cols)
    }
}

/// Challenger/watcher driver for a single disputed 58-bit `StreamReceipt`: holds ONLY public
/// model commitments `(W, H'_W)` plus the client's `(query, ksk_upload, resp)` (zero worker secrets).
pub struct StreamDisputeChallenger<'a> {
    pub model: &'a StreamModelCommitments,
    pub m_rows: usize,
    pub query_b: Vec<i64>,
    pub q_tree: MerkleTree58,
    pub q_chunks: Vec<[u8; PACKED58_SUB16_BYTES]>,
    pub ksk_rows: Vec<Vec<u64>>,
    pub ksk_top_tree: MerkleTree58,
    pub ksk_row_trees: Vec<MerkleTree58>,
    pub ksk_row_chunks: Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>,
    pub b_star: Vec<u64>,
    pub b_star_tree: MerkleTree58,
}

impl<'a> StreamDisputeChallenger<'a> {
    pub fn new(
        model: &'a StreamModelCommitments,
        query: &StreamQuery,
        upload: &[KskUpload],
        resp: &StreamResponse,
    ) -> Result<Self, String> {
        if query.k != model.dim_k
            || resp.n_cols != model.dim_n
            || query.rows != resp.rows
            || query.rows != upload.len()
        {
            return Err("challenger dimensions mismatch".into());
        }
        let (q_tree, q_chunks) = query
            .dispute58_query_tree()
            .ok_or_else(|| "failed to build query tree".to_string())?;
        let (ksk_top_tree, ksk_row_trees, ksk_row_chunks) = ksk_upload_dispute58_tree(upload)
            .ok_or_else(|| "failed to build KSK tree".to_string())?;
        let b_star_tree = resp
            .dispute58_b_star_tree()
            .ok_or_else(|| "failed to build b* tree".to_string())?;
        Ok(Self {
            model,
            m_rows: query.rows,
            query_b: query.b.clone(),
            q_tree,
            q_chunks,
            ksk_rows: upload.iter().map(KskUpload::flatten_gadget_major).collect(),
            ksk_top_tree,
            ksk_row_trees,
            ksk_row_chunks,
            b_star: resp.b_star.clone(),
            b_star_tree,
        })
    }

    pub fn honest_y_cell(&self, row_t: usize, col_j: usize) -> Option<u64> {
        let dots = eval_case_b_column_dots(
            &self.query_b,
            self.model.dim_k,
            row_t,
            &self.model.w_col_blocks[col_j],
            self.model.scale_mode,
            self.model.scale_shift_s,
        )?;
        complete_dot_total(&dots)
    }

    pub fn honest_packing_cell(&self, row_t: usize, col_j: usize) -> Option<u64> {
        let dots = eval_case_a_column_dots(&self.model.h_cols[col_j], &self.ksk_rows[row_t])?;
        complete_dot_total(&dots)
    }

    /// Locate the first column `col_j` in `row_t` whose `b*` disagrees with honest `Y + H'_W ksk_b`.
    pub fn locate_bad_col(&self, row_t: usize) -> Option<usize> {
        for col_j in 0..self.model.dim_n {
            let y_h = self.honest_y_cell(row_t, col_j)?;
            let p_h = self.honest_packing_cell(row_t, col_j)?;
            let expected_b_star = addq58(y_h, p_h);
            if self.b_star[row_t * self.model.dim_n + col_j] != expected_b_star {
                return Some(col_j);
            }
        }
        None
    }

    /// Scan all `0..m_rows` and return the first `(row_t, col_j)` whose `b*` disagrees with
    /// honest `Y + H'_W ksk_b`.
    pub fn locate_bad_cell(&self) -> Option<(usize, usize)> {
        for row_t in 0..self.m_rows {
            if let Some(col_j) = self.locate_bad_col(row_t) {
                return Some((row_t, col_j));
            }
        }
        None
    }

    /// Opening `(b_star_val, b_star_path)` for `OPEN_DISPUTE` / `OPEN_BOND_DISPUTE` / `OPEN_BSTAR`.
    pub fn open_b_star(&self, row_t: usize, col_j: usize) -> (u64, Vec<u8>) {
        let cell_idx = row_t * self.model.dim_n + col_j;
        (self.b_star[cell_idx], self.b_star_tree.prove_bytes(cell_idx))
    }

    /// Build `OpenBondDisputeArgs` binding both `SignedStreamReceipt` and `SignedStreamQueryAuth`.
    pub fn build_open_bond_args(
        &self,
        signed: &SignedStreamReceipt,
        auth: &SignedStreamQueryAuth,
        row_t: usize,
        col_j: usize,
        manifest: Option<ManifestProof>,
        h_manifest: Option<ManifestProof>,
        include_b_star: bool,
    ) -> OpenBondDisputeArgs {
        let b_star_opening = if include_b_star {
            let (val, path) = self.open_b_star(row_t, col_j);
            Some((row_t as u32, col_j as u32, val, path))
        } else {
            None
        };
        OpenBondDisputeArgs {
            receipt: signed.receipt,
            client_pubkey: auth.client_pubkey,
            min_slot: auth.min_slot,
            worker_binding: None,
            manifest,
            h_manifest,
            b_star_opening,
        }
    }

    /// After worker opens `worker_y_val`, choose Case B (if `worker_y_val != honest_y`) or Case A
    /// (if `worker_y_val == honest_y`, so `b* - Y != <h_j, ksk_b[row_t]>`) and return `(case, args)`.
    pub fn select_case_args(
        &self,
        row_t: usize,
        col_j: usize,
        worker_y_val: u64,
        force_case: Option<CaseKind>,
    ) -> Option<(CaseKind, Vec<u8>)> {
        let case = match force_case {
            Some(c) => c,
            None => {
                let y_h = self.honest_y_cell(row_t, col_j)?;
                if worker_y_val != y_h {
                    CaseKind::CaseBMatmul
                } else {
                    CaseKind::CaseAPacking
                }
            }
        };
        match case {
            CaseKind::CaseBMatmul => {
                let mut args = vec![CaseKind::CaseBMatmul as u8];
                args.extend_from_slice(&self.model.w_col_trees[col_j].root());
                args.extend_from_slice(&self.model.w_mat_tree.prove_bytes(col_j));
                Some((case, args))
            }
            CaseKind::CaseAPacking => {
                let mut args = vec![CaseKind::CaseAPacking as u8];
                args.extend_from_slice(&self.model.h_col_trees[col_j].root());
                args.extend_from_slice(&self.ksk_row_trees[row_t].root());
                args.extend_from_slice(&self.model.h_mat_tree.prove_bytes(col_j));
                args.extend_from_slice(&self.ksk_top_tree.prove_bytes(row_t));
                Some((case, args))
            }
            CaseKind::Unselected => None,
        }
    }

    /// Inspect worker's on-chain `COARSE_SUMS` and return `(c_star, args_4b)` for the first lying chunk.
    pub fn pick_bad_chunk_args(
        &self,
        onchain_state: &[u8],
        case: CaseKind,
        row_t: usize,
        col_j: usize,
    ) -> Option<(usize, Vec<u8>)> {
        let posted = read_onchain_coarse_sums(onchain_state)?;
        let dots = self.honest_dots(case, row_t, col_j)?;
        let (_, honest_coarse) = build_prefix_coarse_window_q58(
            &dots,
            onchain_state[off::COARSE_LEVEL],
            onchain_state[off::SUPER_CHUNK],
        );
        let c_star = find_first_bad_coarse_chunk(&posted, &honest_coarse)?;
        Some((c_star, (c_star as u32).to_le_bytes().to_vec()))
    }

    /// Inspect worker's on-chain `FINE_SUMS` in chunk `c_star`, pinpoint `s_local`, and return the
    /// exact `OP_RESOLVE_CASE_B_STEP` or `OP_RESOLVE_CASE_A_STEP` args using ONLY public Merkle paths!
    pub fn resolve_bad_step_args(
        &self,
        onchain_state: &[u8],
        case: CaseKind,
        row_t: usize,
        col_j: usize,
        c_star: usize,
    ) -> Option<(usize, Vec<u8>)> {
        let posted_fine = read_onchain_fine_sums(onchain_state)?;
        let dots = self.honest_dots(case, row_t, col_j)?;
        let (honest_prefix, _) = build_prefix_coarse_q58(&dots);
        let honest_fine = extract_fine_slice_q58(&honest_prefix, dots.len(), c_star);
        let s_local = find_first_bad_fine_step(&posted_fine, &honest_fine)?;
        let args = self.resolve_step_args_at(case, row_t, col_j, c_star, s_local)?;
        Some((s_local, args))
    }

    /// Build `OP_RESOLVE_CASE_{A,B}_STEP` args for an explicit `(c_star, s_local)`.
    pub fn resolve_step_args_at(
        &self,
        case: CaseKind,
        row_t: usize,
        col_j: usize,
        c_star: usize,
        s_local: usize,
    ) -> Option<Vec<u8>> {
        let s_global = c_star * FINE_STEPS + s_local;
        match case {
            CaseKind::CaseBMatmul => {
                let g = s_global / (TILE / SUB_CHUNK);
                let steps_per_row = self.model.dim_k / SUB_CHUNK;
                let q_idx = row_t * steps_per_row + s_global;
                let mut args = vec![s_local as u8];
                args.extend_from_slice(self.q_chunks.get(q_idx)?);
                args.extend_from_slice(self.model.w_col_blocks[col_j].get(g)?);
                args.extend_from_slice(&self.model.w_col_trees[col_j].prove_bytes(g));
                args.extend_from_slice(&self.q_tree.prove_bytes(q_idx));
                Some(args)
            }
            CaseKind::CaseAPacking => {
                let mut args = vec![s_local as u8];
                args.extend_from_slice(self.model.h_col_chunks[col_j].get(s_global)?);
                args.extend_from_slice(self.ksk_row_chunks[row_t].get(s_global)?);
                args.extend_from_slice(&self.model.h_col_trees[col_j].prove_bytes(s_global));
                args.extend_from_slice(&self.ksk_row_trees[row_t].prove_bytes(s_global));
                Some(args)
            }
            CaseKind::Unselected => None,
        }
    }

    fn honest_dots(&self, case: CaseKind, row_t: usize, col_j: usize) -> Option<Vec<u64>> {
        match case {
            CaseKind::CaseBMatmul => eval_case_b_column_dots(
                &self.query_b,
                self.model.dim_k,
                row_t,
                &self.model.w_col_blocks[col_j],
                self.model.scale_mode,
                self.model.scale_shift_s,
            ),
            CaseKind::CaseAPacking => {
                eval_case_a_column_dots(&self.model.h_cols[col_j], &self.ksk_rows[row_t])
            }
            CaseKind::Unselected => None,
        }
    }

    /// Drive a captured [`PendingDispute58Evidence`] bundle all the way through the 2-round
    /// `(Coarse, Fine)` `Dispute58` on-chain court processor (`dreggference-col-dispute` exact
    /// instruction wire layout + `#![no_std]` state machine), verifying:
    /// 1. `QAUTH` + `SignedStreamReceipt` admissibility and 2-signature Ed25519 precompile coverage,
    /// 2. `OpenBondDisputeArgs` serialization & `dispute58_pda` derivation parity,
    /// 3. Every court instruction fits under Solana's `1,232 B` legacy transaction MTU,
    /// 4. Full 2-round `(Coarse, Fine)` adjudication (or worker timeout slashing on withholding),
    /// 5. Permanent `16 B` `DRGD58CL` tombstone on `OP_CLOSE_DISPUTE`.
    #[allow(clippy::too_many_arguments)]
    pub fn drive_dispute58_court(
        &self,
        evidence: &PendingDispute58Evidence,
        expected: &StreamReceiptExpectation,
        court_id: Address,
        program_id: Address,
        challenger: Address,
        start_slot: u64,
        observed_slot: u64,
        max_slot_skew: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58CourtOutcome, String> {
        // 1. Verify full receipt + QAUTH + 2-signature Ed25519 precompile admissibility.
        evidence.verify_admissibility(expected, observed_slot, max_slot_skew)?;

        // 2. Locate disputed cell (automatic for cheating workers; explicit for honest-exoneration tests).
        let (row_t, col_j) = match explicit_cell {
            Some(c) => c,
            None => self
                .locate_bad_cell()
                .ok_or_else(|| "no disagreeing (row, col) cell found in StreamResponse".to_string())?,
        };
        if row_t >= self.m_rows || col_j >= self.model.dim_n {
            return Err(format!(
                "disputed cell ({row_t}, {col_j}) out of bounds for {}x{}",
                self.m_rows, self.model.dim_n
            ));
        }

        // 3. Verify `OpenBondDisputeArgs` wire roundtrip and canonical `dispute58_pda`.
        let bond_args = self.build_open_bond_args(
            &evidence.receipt,
            &evidence.auth,
            row_t,
            col_j,
            None,
            None,
            true,
        );
        let enc = bond_args.encode();
        let dec = OpenBondDisputeArgsRef::decode(&enc[1..])
            .ok_or_else(|| "OpenBondDisputeArgs decode failed".to_string())?;
        if dec.client_pubkey != evidence.auth.client_pubkey
            || dec.min_slot != evidence.auth.min_slot
            || dec.qauth_message() != evidence.auth.message()
        {
            return Err("OpenBondDisputeArgs QAUTH roundtrip mismatch".into());
        }
        let worker_addr = Address::new_from_array(evidence.receipt.receipt.worker);
        let receipt_digest = evidence.receipt.digest();
        let open_bond_ix = ix_open_bond_dispute(&program_id, &court_id, &challenger, &bond_args);
        let (expected_bond_pda, _) =
            dispute58_program_pda(&court_id, &program_id, &worker_addr, &receipt_digest, &challenger);
        if open_bond_ix.accounts[5].pubkey != expected_bond_pda {
            return Err("ix_open_bond_dispute PDA mismatch against dispute58_program_pda".into());
        }
        self.run_dispute58_court_rounds(
            receipt_digest,
            worker_addr,
            evidence.receipt.receipt.query_root,
            evidence.receipt.receipt.ksk_root,
            evidence.receipt.receipt.y_root,
            evidence.receipt.receipt.b_star_root,
            evidence.worker_defense.as_ref(),
            court_id,
            program_id,
            challenger,
            start_slot,
            strategy,
            row_t,
            col_j,
            force_case,
        )
    }

    /// Drive an off-chain Ed448 [`crate::worker_ed448::WorkerStreamReceipt`] +
    /// [`crate::worker_ed448::WorkerQueryAuth`] bundle through the 2-round `(Coarse, Fine)`
    /// `Dispute58` court processor, attributing the worker via
    /// `OperatorId::derive(&receipt.worker, &pq_root)`.
    #[allow(clippy::too_many_arguments)]
    pub fn drive_worker_ed448_dispute58_court(
        &self,
        receipt: &crate::worker_ed448::WorkerStreamReceipt,
        auth: &crate::worker_ed448::WorkerQueryAuth,
        pq_root: [u8; 32],
        worker_defense: Option<&StreamWorkerDefense>,
        court_id: Address,
        challenger: Address,
        start_slot: u64,
        observed_slot: u64,
        max_slot_skew: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58CourtOutcome, String> {
        let expected_b_root = self.b_star_tree.root();
        receipt
            .verify_against_client_auth(auth, &expected_b_root, observed_slot, max_slot_skew)
            .map_err(|e| e.to_string())?;
        if self.q_tree.root() != auth.query_root {
            return Err("evidence query_root mismatch against signed Ed448 QAUTH".into());
        }
        if self.ksk_top_tree.root() != auth.ksk_root {
            return Err("evidence ksk_root mismatch against signed Ed448 QAUTH".into());
        }
        if receipt.m_rows as usize != self.m_rows {
            return Err("WorkerStreamReceipt m_rows mismatch against challenger".into());
        }
        let (row_t, col_j) = match explicit_cell {
            Some(c) => c,
            None => self
                .locate_bad_cell()
                .ok_or_else(|| "no disagreeing (row, col) cell found in StreamResponse".to_string())?,
        };
        if row_t >= self.m_rows || col_j >= self.model.dim_n {
            return Err(format!(
                "disputed cell ({row_t}, {col_j}) out of bounds for {}x{}",
                self.m_rows, self.model.dim_n
            ));
        }
        let op_id = dregg_id::node::OperatorId::derive(&receipt.worker, &pq_root);
        let worker_addr = Address::new_from_array(op_id.0);
        let ed448_source_program = Address::new_from_array(*b"DREGG/ED448-COURT-SOURCE-PROG/v1");
        self.run_dispute58_court_rounds(
            receipt.digest(),
            worker_addr,
            receipt.query_root,
            receipt.ksk_root,
            receipt.y_root,
            receipt.b_star_root,
            worker_defense,
            court_id,
            ed448_source_program,
            challenger,
            start_slot,
            strategy,
            row_t,
            col_j,
            force_case,
        )
    }

    #[allow(clippy::too_many_arguments)]
    fn run_dispute58_court_rounds(
        &self,
        receipt_digest: [u8; 32],
        worker_addr: Address,
        query_root: [u8; 32],
        ksk_root: [u8; 32],
        y_root: [u8; 32],
        b_star_root: [u8; 32],
        worker_defense: Option<&StreamWorkerDefense>,
        court_id: Address,
        source_program: Address,
        challenger: Address,
        start_slot: u64,
        strategy: WorkerCourtStrategy,
        row_t: usize,
        col_j: usize,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58CourtOutcome, String> {
        let (expected_pda, _) = dispute58_program_pda(
            &court_id,
            &source_program,
            &worker_addr,
            &receipt_digest,
            &challenger,
        );
        let source_rec = bond_dispute_record_pda(&source_program, &expected_pda);

        // 4. Open Dispute58 PDA via program-authenticated `OP_OPEN_FROM_PROGRAM` CPI (`has_b_star = 1`)
        //    after receipt/QAUTH admissibility was verified by the caller program.
        let mut proc = Dispute58CourtProcessor::new(court_id, start_slot);
        let (b_val, b_path) = self.open_b_star(row_t, col_j);
        let mut open_data = Vec::with_capacity(1 + 291 + b_path.len());
        open_data.push(d58_op::OPEN_FROM_PROGRAM);
        open_data.push(1); // has_b_star = 1
        open_data.push(self.model.scale_mode as u8);
        open_data.push(self.model.scale_shift_s as u8);
        open_data.extend_from_slice(&receipt_digest);
        open_data.extend_from_slice(worker_addr.as_ref());
        open_data.extend_from_slice(&self.model.w_mat_root());
        open_data.extend_from_slice(&self.model.h_mat_root());
        open_data.extend_from_slice(&query_root);
        open_data.extend_from_slice(&ksk_root);
        open_data.extend_from_slice(&y_root);
        open_data.extend_from_slice(&b_star_root);
        open_data.extend_from_slice(&(self.m_rows as u32).to_le_bytes());
        open_data.extend_from_slice(&(self.model.dim_k as u32).to_le_bytes());
        open_data.extend_from_slice(&(self.model.dim_n as u32).to_le_bytes());
        open_data.extend_from_slice(&(self.model.case_a_len as u32).to_le_bytes());
        open_data.extend_from_slice(&(row_t as u32).to_le_bytes());
        open_data.extend_from_slice(&(col_j as u32).to_le_bytes());
        open_data.extend_from_slice(&b_val.to_le_bytes());
        open_data.extend_from_slice(&b_path);
        let open_ix = Instruction {
            program_id: court_id,
            accounts: vec![
                AccountMeta::new(challenger, true),
                AccountMeta::new(expected_pda, false),
                AccountMeta::new_readonly(source_rec, true),
                AccountMeta::new_readonly(system_program::ID, false),
            ],
            data: open_data,
        };
        proc.execute_open_from_program(&source_program, &open_ix, &challenger)
            .map_err(|e| format!("OPEN_FROM_PROGRAM failed: {e:?}"))?;

        let finalize = |proc: &mut Dispute58CourtProcessor,
                        case_kind: CaseKind,
                        picked_chunk: Option<usize>,
                        resolved_step_local: Option<usize>,
                        resolved_step_global: Option<usize>|
         -> Result<Dispute58CourtOutcome, String> {
            let status = proc
                .status()
                .ok_or_else(|| "invalid Dispute58 status after adjudication".to_string())?;
            let fault_kind = proc.fault_kind().unwrap_or(FaultKind::None);
            let verdict = match status {
                Dispute58Status::SlashWorker => Verdict::SlashWorker,
                Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
                other => {
                    return Err(format!("Dispute58 did not reach terminal verdict: {other:?}"));
                }
            };
            let state_snapshot = proc.state().to_vec();
            let close_ix = ix_d58_close_dispute(
                &court_id,
                &expected_pda,
                &challenger,
                &worker_addr,
                Some(&source_rec),
            );
            proc.execute(&close_ix, &challenger)
                .map_err(|e| format!("CLOSE_DISPUTE failed: {e:?}"))?;
            let tombstone = proc
                .closed_tombstone()
                .ok_or_else(|| "missing DRGD58CL tombstone after CLOSE_DISPUTE".to_string())?;
            Ok(Dispute58CourtOutcome {
                verdict,
                status,
                fault_kind,
                case_kind,
                row_t,
                col_j,
                picked_chunk,
                resolved_step_local,
                resolved_step_global,
                tx_count: proc.instructions_executed().len(),
                max_tx_bytes: proc.max_tx_bytes(),
                onchain_state: state_snapshot,
                tombstone,
                instructions: proc.instructions_executed().to_vec(),
            })
        };

        // 5. Round 1 (`OP_WORKER_OPEN_Y`, or slash via timeout if worker withholds Y).
        let Some(defense) = worker_defense else {
            proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
            let to_ix = ix_d58_claim_timeout(&court_id, &expected_pda, &challenger);
            proc.execute(&to_ix, &challenger)
                .map_err(|e| format!("CLAIM_TIMEOUT(Y) failed: {e:?}"))?;
            return finalize(&mut proc, CaseKind::Unselected, None, None, None);
        };
        if matches!(strategy, WorkerCourtStrategy::WithholdY) {
            proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
            let to_ix = ix_d58_claim_timeout(&court_id, &expected_pda, &challenger);
            proc.execute(&to_ix, &challenger)
                .map_err(|e| format!("CLAIM_TIMEOUT(WithholdY) failed: {e:?}"))?;
            return finalize(&mut proc, CaseKind::Unselected, None, None, None);
        }
        proc.advance_slot(1);
        let (y_val, open_y_raw) = defense
            .open_y_args(row_t, col_j)
            .ok_or_else(|| "worker defense failed to build open_y_args".to_string())?;
        let open_y_ix =
            ix_d58_worker_open_y(&court_id, &expected_pda, &worker_addr, y_val, &open_y_raw[8..]);
        proc.execute(&open_y_ix, &worker_addr)
            .map_err(|e| format!("WORKER_OPEN_Y failed: {e:?}"))?;

        // 6. Round 2 (`OP_SELECT_CASE`: Case B if worker_y != honest_y, else Case A).
        proc.advance_slot(1);
        let (case_kind, _sel_raw) = self
            .select_case_args(row_t, col_j, y_val, force_case)
            .ok_or_else(|| "challenger failed to build select_case_args".to_string())?;
        let select_ix = match case_kind {
            CaseKind::CaseBMatmul => ix_d58_select_case_b(
                &court_id,
                &expected_pda,
                &challenger,
                &self.model.w_col_trees[col_j].root(),
                &self.model.w_mat_tree.prove_bytes(col_j),
            ),
            CaseKind::CaseAPacking => ix_d58_select_case_a(
                &court_id,
                &expected_pda,
                &challenger,
                &self.model.h_col_trees[col_j].root(),
                &self.ksk_row_trees[row_t].root(),
                &self.model.h_mat_tree.prove_bytes(col_j),
                &self.ksk_top_tree.prove_bytes(row_t),
            ),
            CaseKind::Unselected => return Err("select_case produced Unselected".into()),
        };
        proc.execute(&select_ix, &challenger)
            .map_err(|e| format!("SELECT_CASE failed: {e:?}"))?;

        // 7. Round 3 (`OP_WORKER_POST_COARSE`, or slash via timeout if WithholdCoarse).
        if matches!(strategy, WorkerCourtStrategy::WithholdCoarse) {
            proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
            let to_ix = ix_d58_claim_timeout(&court_id, &expected_pda, &challenger);
            proc.execute(&to_ix, &challenger)
                .map_err(|e| format!("CLAIM_TIMEOUT(WithholdCoarse) failed: {e:?}"))?;
            return finalize(&mut proc, case_kind, None, None, None);
        }
        let Some((worker_prefix, c_star)) = local_coarse_rounds(
            &mut proc, self, defense, strategy, &court_id, &expected_pda, &worker_addr, &challenger,
        )? else {
            return finalize(&mut proc, case_kind, None, None, None);
        };

        // 9. Round 5 (`OP_WORKER_POST_FINE`, or slash via timeout if WithholdFine).
        if matches!(strategy, WorkerCourtStrategy::WithholdFine) {
            proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
            let to_ix = ix_d58_claim_timeout(&court_id, &expected_pda, &challenger);
            proc.execute(&to_ix, &challenger)
                .map_err(|e| format!("CLAIM_TIMEOUT(WithholdFine) failed: {e:?}"))?;
            return finalize(&mut proc, case_kind, Some(c_star), None, None);
        }
        proc.advance_slot(1);
        let (fine_vals, _) =
            StreamWorkerDefense::post_fine_args(&worker_prefix, worker_prefix.len() - 1, c_star);
        let fine_ix = ix_d58_worker_post_fine(&court_id, &expected_pda, &worker_addr, &fine_vals);
        proc.execute(&fine_ix, &worker_addr)
            .map_err(|e| format!("WORKER_POST_FINE failed: {e:?}"))?;
        if proc.status() == Some(Dispute58Status::SlashWorker) {
            return finalize(&mut proc, case_kind, Some(c_star), None, None);
        }

        // 10. Round 6 (`OP_RESOLVE_CASE_{B,A}_STEP`, or verify all steps match honest -> ExonerateWorker).
        proc.advance_slot(1);
        if let Some((s_local, _)) =
            self.resolve_bad_step_args(proc.state(), case_kind, row_t, col_j, c_star)
        {
            let res_ix = self.build_resolve_step_ix(
                &court_id,
                &expected_pda,
                &challenger,
                case_kind,
                row_t,
                col_j,
                c_star,
                s_local,
            )?;
            proc.execute(&res_ix, &challenger)
                .map_err(|e| format!("RESOLVE_STEP failed: {e:?}"))?;
            let s_global = c_star * FINE_STEPS + s_local;
            return finalize(&mut proc, case_kind, Some(c_star), Some(s_local), Some(s_global));
        }

        // Honest worker: every single step in chunk `c_star` MUST fail with `StepMatchesHonest`!
        for s_local in 0..fine_vals.len() {
            let res_ix = self.build_resolve_step_ix(
                &court_id,
                &expected_pda,
                &challenger,
                case_kind,
                row_t,
                col_j,
                c_star,
                s_local,
            )?;
            let err = proc
                .execute(&res_ix, &challenger)
                .expect_err("honest step must never slash worker");
            if err != Dispute58Error::StepMatchesHonest {
                return Err(format!(
                    "expected StepMatchesHonest on honest step {s_local}, got {err:?}"
                ));
            }
        }
        proc.advance_slot(ROUND_TIMEOUT_SLOTS + 1);
        let to_ix = ix_d58_claim_timeout(&court_id, &expected_pda, &worker_addr);
        proc.execute(&to_ix, &worker_addr)
            .map_err(|e| format!("CLAIM_TIMEOUT(Exonerate) failed: {e:?}"))?;
        finalize(&mut proc, case_kind, Some(c_star), None, None)
    }

    #[allow(clippy::too_many_arguments)]
    fn build_resolve_step_ix(
        &self,
        court_id: &Address,
        pda: &Address,
        challenger: &Address,
        case: CaseKind,
        row_t: usize,
        col_j: usize,
        c_star: usize,
        s_local: usize,
    ) -> Result<Instruction, String> {
        let s_global = c_star * FINE_STEPS + s_local;
        match case {
            CaseKind::CaseBMatmul => {
                let g = s_global / (TILE / SUB_CHUNK);
                let steps_per_row = self.model.dim_k / SUB_CHUNK;
                let q_idx = row_t * steps_per_row + s_global;
                let b_packed = self
                    .q_chunks
                    .get(q_idx)
                    .ok_or_else(|| "q_chunk index out of bounds".to_string())?;
                let w_block = self.model.w_col_blocks[col_j]
                    .get(g)
                    .ok_or_else(|| "w_block index out of bounds".to_string())?;
                let w_path = self.model.w_col_trees[col_j].prove_bytes(g);
                let q_path = self.q_tree.prove_bytes(q_idx);
                Ok(ix_d58_resolve_case_b_step(
                    court_id,
                    pda,
                    challenger,
                    s_local as u8,
                    b_packed,
                    w_block,
                    &w_path,
                    &q_path,
                ))
            }
            CaseKind::CaseAPacking => {
                let h_packed = self.model.h_col_chunks[col_j]
                    .get(s_global)
                    .ok_or_else(|| "h_chunk index out of bounds".to_string())?;
                let k_packed = self.ksk_row_chunks[row_t]
                    .get(s_global)
                    .ok_or_else(|| "k_chunk index out of bounds".to_string())?;
                let h_path = self.model.h_col_trees[col_j].prove_bytes(s_global);
                let k_path = self.ksk_row_trees[row_t].prove_bytes(s_global);
                Ok(ix_d58_resolve_case_a_step(
                    court_id,
                    pda,
                    challenger,
                    s_local as u8,
                    h_packed,
                    k_packed,
                    &h_path,
                    &k_path,
                ))
            }
            CaseKind::Unselected => Err("cannot resolve Unselected case".into()),
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn validate_court_case_identity(
        &self,
        st: &[u8],
        evidence: &PendingDispute58Evidence,
        worker: &Address,
        challenger: &Address,
        source_record: Option<Address>,
        row_t: usize,
        col_j: usize,
    ) -> Result<(), String> {
        if st.len() != DISPUTE58_STATE_LEN {
            return Err("malformed Dispute58 state length".into());
        }
        let expected_roots = [
            (off::RECEIPT_DIGEST, evidence.receipt.digest()),
            (off::WORKER, worker.to_bytes()),
            (off::CHALLENGER, challenger.to_bytes()),
            (off::SOURCE_RECORD, source_record.map(|a| a.to_bytes()).unwrap_or([0u8; 32])),
            (off::W_MAT_ROOT, self.model.w_mat_root()),
            (off::H_MAT_ROOT, self.model.h_mat_root()),
            (off::QUERY_ROOT, evidence.receipt.receipt.query_root),
            (off::KSK_ROOT, evidence.receipt.receipt.ksk_root),
            (off::Y_ROOT, evidence.receipt.receipt.y_root),
            (off::B_STAR_ROOT, evidence.receipt.receipt.b_star_root),
        ];
        for (at, expected) in expected_roots {
            if st[at..at + 32] != expected {
                return Err(format!("on-chain Dispute58 case identity mismatch at byte {at}"));
            }
        }
        if st[off::SCALE_MODE] != self.model.scale_mode as u8
            || st[off::SCALE_SHIFT_S] != self.model.scale_shift_s as u8
            || state_u32(st, off::M_ROWS) != self.m_rows as u32
            || state_u32(st, off::DIM_K) != self.model.dim_k as u32
            || state_u32(st, off::DIM_N) != self.model.dim_n as u32
            || state_u32(st, off::CASE_A_LEN) != self.model.case_a_len as u32
            || state_u32(st, off::ROW_T) != row_t as u32
            || state_u32(st, off::COL_J) != col_j as u32
        {
            return Err("on-chain Dispute58 case dimensions or disputed cell mismatch".into());
        }
        Ok(())
    }

    /// Drive this evidence through the 2-round `(Coarse, Fine)` `Dispute58` court on any
    /// [`DisputeTxExecutor`]: a live cluster over JSON-RPC ([`crate::chain::RpcChainClient`]) or an
    /// in-process SBF VM. The driver is a function of the on-chain case state alone: each turn
    /// reads the PDA, and whoever the court is waiting on moves.
    /// Repeating the same opening after a lost reply first checks the
    /// derived PDA. A live case must match the full evidence and cell before
    /// any further move. A tombstone alone cannot reconstruct that evidence.
    ///
    /// * [`Dispute58Opening::Bond`] is the production path: the challenger's `ML-DSA-44` job for
    ///   the receipt (`OPEN` / `WRITE` / `STEP_MLDSA_RECEIPT_JOB`) is cranked to `ACCEPTED`, then
    ///   `OPEN_BOND_DISPUTE` opens the case by CPI. The case is left decided but open, because the
    ///   court only closes it once its bond record is settled (`SETTLE_BOND_SLASH` or
    ///   `RELEASE_BOND_DISPUTE`); finish with [`close_dispute58_with_executor`].
    /// * [`Dispute58Opening::Standalone`] opens `OP_OPEN_DISPUTE` under the worker's signed open
    ///   statement and closes the case to its `DRGD58CL` tombstone.
    /// * [`Dispute58Counterparty::Remote`] waits for each worker round on chain and claims the
    ///   timeout of a round the worker lets expire; the worker process answers with
    ///   [`defend_dispute58_with_executor`].
    #[allow(clippy::too_many_arguments)]
    pub fn drive_dispute58_with_executor<E: DisputeTxExecutor + ?Sized>(
        &self,
        evidence: &PendingDispute58Evidence,
        expected: &StreamReceiptExpectation,
        exec: &mut E,
        court_id: Address,
        opening: &Dispute58Opening,
        challenger: &Keypair,
        counterparty: Dispute58Counterparty<'_>,
        observed_slot: u64,
        max_slot_skew: u64,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58ChainOutcome, String> {
        evidence.verify_admissibility(expected, observed_slot, max_slot_skew)?;
        let worker_addr = Address::new_from_array(evidence.receipt.receipt.worker);
        let (in_process, strategy) = match counterparty {
            Dispute58Counterparty::InProcess { worker, strategy } => {
                if worker.pubkey() != worker_addr {
                    return Err("worker Keypair pubkey does not match SignedStreamReceipt.worker".into());
                }
                (Some(worker), strategy)
            }
            Dispute58Counterparty::Remote => (None, WorkerCourtStrategy::BestDefense { lie_step: 0 }),
        };
        let (row_t, col_j) = match explicit_cell {
            Some(c) => c,
            None => self
                .locate_bad_cell()
                .ok_or_else(|| "no disagreeing (row, col) cell found in StreamResponse".to_string())?,
        };
        if row_t >= self.m_rows || col_j >= self.model.dim_n {
            return Err(format!(
                "disputed cell ({row_t}, {col_j}) out of bounds for {}x{}",
                self.m_rows, self.model.dim_n
            ));
        }
        let chal_addr = challenger.pubkey();
        let receipt_digest = evidence.receipt.digest();
        let mut log = CourtTxLog::default();

        // A prior OPEN may have landed even when its reply was lost. Probe
        // before re-signing or re-uploading a consumed receipt job. Reuse
        // this read for the first turn, including all case identity checks.
        let mut observed_state = None;
        let (pda, source_record) = match opening {
            Dispute58Opening::Standalone { worker_open_sig } => {
                let (b_val, b_path) = self.open_b_star(row_t, col_j);
                let open_args = D58OpenDisputeArgs {
                    scale_mode: self.model.scale_mode,
                    scale_shift_s: self.model.scale_shift_s,
                    receipt_digest,
                    worker: worker_addr,
                    w_matrix_root: self.model.w_mat_root(),
                    h_matrix_root: self.model.h_mat_root(),
                    query_root: evidence.receipt.receipt.query_root,
                    ksk_root: evidence.receipt.receipt.ksk_root,
                    y_root: evidence.receipt.receipt.y_root,
                    b_star_root: evidence.receipt.receipt.b_star_root,
                    m_rows: self.m_rows as u32,
                    dim_k: self.model.dim_k as u32,
                    dim_n: self.model.dim_n as u32,
                    case_a_len: self.model.case_a_len as u32,
                    row_t: row_t as u32,
                    col_j: col_j as u32,
                    b_star_val: b_val,
                    b_star_path: b_path,
                };
                let (pda, _) = d58_standalone_pda(&court_id, &open_args);
                observed_state = exec.account_data(&pda)?;
                if observed_state.is_none() {
                    let open_sig: [u8; 64] = match (worker_open_sig, in_process) {
                        (Some(sig), _) => *sig,
                        (None, Some(worker)) => worker
                            .sign_message(&d58_open_statement_message(&court_id, &open_args))
                            .into(),
                        (None, None) => {
                            return Err(
                                "a standalone open against a remote worker needs its signed open statement".into(),
                            )
                        }
                    };
                    let ed_ix = ix_d58_open_statement_sig(&court_id, &open_args, &open_sig, 1);
                    let open_ix = ix_d58_open_dispute(&court_id, &chal_addr, &open_args);
                    court_send(exec, &mut log, &[ed_ix, open_ix], challenger, "OPEN_DISPUTE")?;
                }
                (pda, None)
            }
            Dispute58Opening::Bond {
                program_id,
                manifest,
                h_manifest,
                pq_step_rows,
            } => {
                let (pda, _) =
                    dispute58_program_pda(&court_id, program_id, &worker_addr, &receipt_digest, &chal_addr);
                observed_state = exec.account_data(&pda)?;
                if observed_state.is_none() {
                    // Post-quantum gate: the worker's ML-DSA-44 attestation of this receipt is verified
                    // on chain in the challenger's job account before the dispute may open.
                    ensure_receipt_job(
                        exec, &mut log, program_id, challenger, &worker_addr,
                        &receipt_digest, &evidence.receipt.pq, *pq_step_rows,
                    )?;
                    let bond_args = self.build_open_bond_args(
                        &evidence.receipt,
                        &evidence.auth,
                        row_t,
                        col_j,
                        manifest.clone(),
                        h_manifest.clone(),
                        true,
                    );
                    let sig_ix = ix_stream_receipt_sig(
                        &evidence.receipt.receipt,
                        &evidence.receipt.worker_sig,
                        &evidence.auth.client_pubkey,
                        evidence.auth.min_slot,
                        &evidence.auth.signature,
                    );
                    let open_ix = ix_open_bond_dispute(program_id, &court_id, &chal_addr, &bond_args);
                    court_send(exec, &mut log, &[sig_ix, open_ix], challenger, "OPEN_BOND_DISPUTE")?;
                }
                (pda, Some(bond_dispute_record_pda(program_id, &pda)))
            }
            Dispute58Opening::Resume { pda, source_record } => (*pda, *source_record),
        };

        let lie_step = match strategy {
            WorkerCourtStrategy::BestDefense { lie_step } => lie_step,
            _ => 0,
        };
        let defense = evidence.worker_defense.as_ref();
        let mut case_kind = CaseKind::Unselected;
        let mut picked_chunk: Option<usize> = None;
        let mut resolved_step_local: Option<usize> = None;
        let mut decided: Option<Vec<u8>> = None;
        // The validated cell and selected case cannot change between turns.
        // Keep only its local arithmetic. Never cache remote sums or status.
        let honest = std::cell::OnceCell::new();
        let mut picked_prefix = None;
        for _ in 0..COURT_MAX_TURNS {
            let st = match observed_state.take() {
                Some(st) => st,
                None => court_state(&*exec, &pda)?,
            };
            if tombstone_verdict(&st).is_some() {
                return Err("Dispute58 case already closed; full case evidence unavailable".into());
            }
            let status = check_state_magic(&st).map_err(|e| format!("{e:?}"))?;
            self.validate_court_case_identity(
                &st,
                evidence,
                &worker_addr,
                &chal_addr,
                source_record,
                row_t,
                col_j,
            )?;
            (case_kind, picked_chunk) =
                recover_court_progress(&st, status, case_kind, picked_chunk)?;
            match status {
                Dispute58Status::SlashWorker | Dispute58Status::ExonerateWorker => {
                    decided = Some(st);
                    break;
                }
                Dispute58Status::WaitingWorkerY
                | Dispute58Status::WaitingWorkerCoarse
                | Dispute58Status::WaitingWorkerFine => {
                    let withheld = match status {
                        Dispute58Status::WaitingWorkerY => {
                            matches!(strategy, WorkerCourtStrategy::WithholdY) || defense.is_none()
                        }
                        Dispute58Status::WaitingWorkerCoarse => {
                            matches!(strategy, WorkerCourtStrategy::WithholdCoarse)
                        }
                        _ => matches!(strategy, WorkerCourtStrategy::WithholdFine),
                    };
                    match (in_process, defense) {
                        (Some(worker), Some(defense)) if !withheld => worker_court_move(
                            exec,
                            &mut log,
                            &court_id,
                            &pda,
                            worker,
                            defense,
                            self.model,
                            &st,
                            status,
                            Some(lie_step),
                        )?,
                        _ => {
                            if in_process.is_some() {
                                exec.wait_until_slot(state_u64(&st, off::DEADLINE_SLOT).saturating_add(1))?;
                            } else {
                                let latest = await_court_round(exec, &pda, status)?;
                                if check_state_magic(&latest).ok() != Some(status) {
                                    observed_state = Some(latest);
                                    continue;
                                }
                            }
                            observed_state = claim_court_timeout(
                                exec, &mut log, &court_id, &pda, challenger, status,
                            )?;
                        }
                    }
                }
                Dispute58Status::WaitingSelectCase => {
                    let y_val = state_u64(&st, off::Y_VAL);
                    let (kind, _) = self
                        .select_case_args(row_t, col_j, y_val, force_case)
                        .ok_or_else(|| "select_case_args failed".to_string())?;
                    let select_ix = match kind {
                        CaseKind::CaseBMatmul => ix_d58_select_case_b(
                            &court_id,
                            &pda,
                            &chal_addr,
                            &self.model.w_col_trees[col_j].root(),
                            &self.model.w_mat_tree.prove_bytes(col_j),
                        ),
                        CaseKind::CaseAPacking => ix_d58_select_case_a(
                            &court_id,
                            &pda,
                            &chal_addr,
                            &self.model.h_col_trees[col_j].root(),
                            &self.ksk_row_trees[row_t].root(),
                            &self.model.h_mat_tree.prove_bytes(col_j),
                            &self.ksk_top_tree.prove_bytes(row_t),
                        ),
                        CaseKind::Unselected => return Err("Unselected case".into()),
                    };
                    court_send(exec, &mut log, &[select_ix], challenger, "SELECT_CASE")?;
                    case_kind = kind;
                }
                Dispute58Status::WaitingPickChunk => {
                    let dots = honest
                        .get_or_init(|| self.honest_dots(case_kind, row_t, col_j))
                        .as_deref()
                        .ok_or("cannot pick a Dispute58 chunk without selected-case honest dots")?;
                    let posted = read_onchain_coarse_sums(&st).ok_or("invalid posted coarse sums")?;
                    let (prefix, coarse) = build_prefix_coarse_window_q58(
                        dots, st[off::COARSE_LEVEL], st[off::SUPER_CHUNK],
                    );
                    if posted.len() != coarse.len() || coarse.is_empty() {
                        return Err("Dispute58 coarse window differs from the selected case".into());
                    }
                    // An honest answer still needs a valid pick to reach exoneration.
                    let c_star = find_first_bad_coarse_chunk(&posted, &coarse).unwrap_or(0);
                    if st[off::COARSE_LEVEL] == 0 {
                        picked_prefix = Some(prefix);
                    }
                    court_send(
                        exec,
                        &mut log,
                        &[ix_d58_challenger_pick_chunk(&court_id, &pda, &chal_addr, c_star as u32)],
                        challenger,
                        "CHALLENGER_PICK_CHUNK",
                    )?;
                    if st[off::COARSE_LEVEL] == 0 {
                        let super_base = (st[off::SUPER_CHUNK] as usize)
                            * dreggference_wire::col_dispute::dispute58::MAX_COARSE_CHUNKS;
                        picked_chunk = Some(super_base + c_star);
                    }
                }
                Dispute58Status::FinePosted => {
                    let c_star = picked_chunk
                        .ok_or_else(|| "court reached FinePosted before a chunk was picked".to_string())?;
                    if resolved_step_local.is_some() {
                        return Err("RESOLVE_STEP left the case undecided".into());
                    }
                    let deadline = state_u64(&st, off::DEADLINE_SLOT);
                    // A cold resume at FinePosted reconstructs just once. A
                    // running challenger already computed the same prefix
                    // during chunk selection. Build Merkle paths only for
                    // the final instruction, never for a discarded argument.
                    let prefix = match picked_prefix.take() {
                        Some(prefix) => prefix,
                        None => {
                            let dots = self.honest_dots(case_kind, row_t, col_j)
                                .ok_or("missing Dispute58 honest dots at fine round")?;
                            build_prefix_coarse_q58(&dots).0
                        }
                    };
                    let posted = read_onchain_fine_sums(&st).ok_or("invalid posted fine sums")?;
                    let steps = prefix.len() - 1;
                    if steps != state_u32(&st, off::TOTAL_STEPS) as usize {
                        return Err("Dispute58 step count differs from the selected case".into());
                    }
                    let fine = extract_fine_slice_q58(&prefix, steps, c_star);
                    if posted.len() != fine.len() {
                        return Err("Dispute58 fine window differs from the selected case".into());
                    }
                    match find_first_bad_fine_step(&posted, &fine) {
                        Some(s_local) => {
                            let res_ix = self.build_resolve_step_ix(
                                &court_id, &pda, &chal_addr, case_kind, row_t, col_j, c_star, s_local,
                            )?;
                            court_send(exec, &mut log, &[res_ix], challenger, "RESOLVE_STEP")?;
                            resolved_step_local = Some(s_local);
                        }
                        // Every posted fine step is the honest one: the challenge has failed.
                        None => {
                            // Negative resolve probes belong in the processor tests.
                            // No fee-bearing instruction is needed to concede.
                            exec.wait_until_slot(deadline.saturating_add(1))?;
                            let latest = court_state(&*exec, &pda)?;
                            observed_state = if check_state_magic(&latest).ok() == Some(status) {
                                claim_court_timeout(
                                    exec, &mut log, &court_id, &pda,
                                    in_process.unwrap_or(challenger), status,
                                )?
                            } else {
                                Some(latest)
                            };
                        }
                    }
                }
                other => return Err(format!("unexpected Dispute58 court status {other:?}")),
            }
        }

        let st_final = decided.ok_or_else(|| "Dispute58 court did not reach a verdict".to_string())?;
        let status = check_state_magic(&st_final).map_err(|e| format!("{e:?}"))?;
        let fault_kind = decode_fault_kind(st_final[off::FAULT_KIND]).unwrap_or(FaultKind::None);
        let verdict = match status {
            Dispute58Status::SlashWorker => Verdict::SlashWorker,
            Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
            other => return Err(format!("unexpected terminal status: {other:?}")),
        };
        let tombstone = match source_record {
            None => {
                let delivery = court_send(
                    exec,
                    &mut log,
                    &[ix_d58_close_dispute(&court_id, &pda, &chal_addr, &worker_addr, None)],
                    challenger,
                    "CLOSE_DISPUTE",
                );
                if let Err(DisputeTxError::Rejected(reason)) = &delivery {
                    return Err(format!("rejected: {reason}"));
                }
                // A CLOSE reply may be lost after the account shrinks. We can
                // reconcile it here because we still have the validated final
                // state. A transport failure alone never establishes closure.
                let bytes = court_state(&*exec, &pda)?;
                if tombstone_verdict(&bytes) != Some(verdict)
                    || bytes[9] != st_final[off::FAULT_KIND]
                {
                    delivery?;
                    return Err("Dispute58 tombstone differs from the verified verdict".into());
                }
                let tomb: [u8; DISPUTE58_TOMBSTONE_LEN] =
                    bytes.try_into().map_err(|_| "bad tombstone len")?;
                Some(tomb)
            }
            Some(_) => None,
        };
        Ok(Dispute58ChainOutcome {
            pda,
            source_record,
            verdict,
            status,
            fault_kind,
            case_kind,
            row_t,
            col_j,
            picked_chunk,
            resolved_step_local,
            resolved_step_global: resolved_step_local
                .zip(picked_chunk)
                .map(|(s_local, c_star)| c_star * FINE_STEPS + s_local),
            tx_count: log.instructions.len(),
            max_tx_bytes: log.max_tx_bytes,
            onchain_state: st_final,
            tombstone,
            instructions: log.instructions,
        })
    }

    /// [`Self::drive_dispute58_with_executor`] on an in-process `LiteSVM` holding the compiled
    /// `dreggference_col_dispute.so` at `court_id`: a standalone open, with this process also
    /// playing the worker's rounds under `strategy`.
    #[cfg(feature = "litesvm-harness")]
    #[allow(clippy::too_many_arguments)]
    pub fn drive_dispute58_on_litesvm(
        &self,
        evidence: &PendingDispute58Evidence,
        expected: &StreamReceiptExpectation,
        svm: &mut litesvm::LiteSVM,
        court_id: Address,
        challenger: &Keypair,
        worker: &Keypair,
        observed_slot: u64,
        max_slot_skew: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<Dispute58CourtOutcome, String> {
        let mut exec = crate::chain::LiteSvmDisputeExecutor(svm);
        self.drive_dispute58_with_executor(
            evidence,
            expected,
            &mut exec,
            court_id,
            &Dispute58Opening::Standalone { worker_open_sig: None },
            challenger,
            Dispute58Counterparty::InProcess { worker, strategy },
            observed_slot,
            max_slot_skew,
            explicit_cell,
            force_case,
        )?
        .into_court_outcome()
    }
}

/// Outcome of one court transaction that did not land.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DisputeTxError {
    /// The cluster executed or simulated the transaction and the runtime or the program refused it.
    Rejected(String),
    /// The transaction was not delivered or not confirmed; nothing is known about its effect.
    Transport(String),
}

impl std::fmt::Display for DisputeTxError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Rejected(m) => write!(f, "rejected: {m}"),
            Self::Transport(m) => write!(f, "not delivered: {m}"),
        }
    }
}

impl From<DisputeTxError> for String {
    fn from(e: DisputeTxError) -> Self {
        e.to_string()
    }
}

/// The chain surface the `Dispute58` court drivers need: submit one transaction signed and paid by
/// one key, read an account, read the slot, and wait for a slot. Every [`ChainClient`] is one, so
/// the same driver runs against a live cluster and against an in-process SBF VM.
pub trait DisputeTxExecutor {
    fn submit(&mut self, ixs: &[Instruction], signer: &dyn SolSigner) -> Result<(), DisputeTxError>;
    fn account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, String>;
    fn current_slot(&self) -> Result<u64, String>;
    /// Return once the cluster is at `slot` or later.
    fn wait_until_slot(&mut self, slot: u64) -> Result<(), String>;
}

impl<C: ChainClient + ?Sized> DisputeTxExecutor for C {
    fn submit(&mut self, ixs: &[Instruction], signer: &dyn SolSigner) -> Result<(), DisputeTxError> {
        match self.send_and_confirm(ixs, signer, &[signer]) {
            Ok(_) => Ok(()),
            Err(ChainError::TransactionFailed { message, logs }) => {
                Err(DisputeTxError::Rejected(format!("{message}\n{logs}")))
            }
            Err(e) => Err(DisputeTxError::Transport(e.to_string())),
        }
    }

    fn account_data(&self, address: &Address) -> Result<Option<Vec<u8>>, String> {
        self.get_account_data(address).map_err(|e| e.to_string())
    }

    fn current_slot(&self) -> Result<u64, String> {
        self.get_slot().map_err(|e| e.to_string())
    }

    fn wait_until_slot(&mut self, slot: u64) -> Result<(), String> {
        self.wait_for_slot(slot).map_err(|e| e.to_string())
    }
}

/// How a `Dispute58` case is opened on chain.
#[derive(Clone, Debug)]
pub enum Dispute58Opening {
    /// Standalone `OP_OPEN_DISPUTE` (`DRGD58OP1`), authorized by the worker's Ed25519 signature
    /// over the open statement of the disputed cell. `None` signs with the in-process worker key.
    Standalone { worker_open_sig: Option<[u8; 64]> },
    /// Bond-direct `OPEN_BOND_DISPUTE` on the protocol program `program_id`, behind the
    /// challenger's accepted `ML-DSA-44` receipt job. `manifest` / `h_manifest` bind the `W` and
    /// `H'_W` roots to the registered model; `pq_step_rows` is the rows verified per
    /// `STEP_MLDSA_RECEIPT_JOB` ([`dreggference_sdk::pq_receipt::DEFAULT_STEP_ROWS`]).
    Bond {
        program_id: Address,
        manifest: Option<ManifestProof>,
        h_manifest: Option<ManifestProof>,
        pq_step_rows: u8,
    },
    /// Resume an existing case after a challenger restart without submitting another open. The
    /// driver validates the fetched state's complete case identity before making any move.
    Resume {
        pda: Address,
        source_record: Option<Address>,
    },
}

/// Who answers the worker's rounds of a driven case.
#[derive(Clone, Copy)]
pub enum Dispute58Counterparty<'a> {
    /// This process holds the worker key and plays its rounds under `strategy`.
    InProcess { worker: &'a Keypair, strategy: WorkerCourtStrategy },
    /// The worker is another process. Its rounds are awaited on chain until their deadline, and
    /// an expired round is claimed as a timeout.
    Remote,
}

/// Record of a case driven by [`StreamDisputeChallenger::drive_dispute58_with_executor`].
#[derive(Clone, Debug)]
pub struct Dispute58ChainOutcome {
    /// The `Dispute58` case account.
    pub pda: Address,
    /// The bond record of a bond-direct case; `None` for a standalone case.
    pub source_record: Option<Address>,
    pub verdict: Verdict,
    pub status: Dispute58Status,
    pub fault_kind: FaultKind,
    pub case_kind: CaseKind,
    pub row_t: usize,
    pub col_j: usize,
    pub picked_chunk: Option<usize>,
    pub resolved_step_local: Option<usize>,
    pub resolved_step_global: Option<usize>,
    pub tx_count: usize,
    pub max_tx_bytes: usize,
    /// The decided case state, read before any close.
    pub onchain_state: Vec<u8>,
    /// The `DRGD58CL` tombstone of a closed standalone case; `None` while a bond-direct case
    /// waits for its bond record to settle.
    pub tombstone: Option<[u8; DISPUTE58_TOMBSTONE_LEN]>,
    pub instructions: Vec<Instruction>,
}

impl Dispute58ChainOutcome {
    /// The record of a closed case; fails for a case still open for settlement.
    pub fn into_court_outcome(self) -> Result<Dispute58CourtOutcome, String> {
        let tombstone = self
            .tombstone
            .ok_or_else(|| "Dispute58 case is not closed yet".to_string())?;
        Ok(Dispute58CourtOutcome {
            verdict: self.verdict,
            status: self.status,
            fault_kind: self.fault_kind,
            case_kind: self.case_kind,
            row_t: self.row_t,
            col_j: self.col_j,
            picked_chunk: self.picked_chunk,
            resolved_step_local: self.resolved_step_local,
            resolved_step_global: self.resolved_step_global,
            tx_count: self.tx_count,
            max_tx_bytes: self.max_tx_bytes,
            onchain_state: self.onchain_state,
            tombstone,
            instructions: self.instructions,
        })
    }
}

/// Compute-unit limit requested for one `STEP_MLDSA_RECEIPT_JOB` transaction.
const MLDSA_STEP_CU_LIMIT: u32 = 1_400_000;
/// Upper bound on court turns one driver takes; a full `(Coarse, Fine)` case needs nine.
const COURT_MAX_TURNS: usize = 32;
/// Slots between two reads of a case while the other party's round is pending.
const COURT_POLL_SLOTS: u64 = 4;

#[derive(Default)]
struct CourtTxLog {
    /// The last instruction of every landed transaction, in order.
    instructions: Vec<Instruction>,
    max_tx_bytes: usize,
}

fn state_u32(st: &[u8], at: usize) -> u32 {
    u32::from_le_bytes(st[at..at + 4].try_into().expect("4 bytes"))
}

fn state_u64(st: &[u8], at: usize) -> u64 {
    u64::from_le_bytes(st[at..at + 8].try_into().expect("8 bytes"))
}

/// Recover the selected case and picked chunk from the fetched court state after a restart, while
/// ensuring a live process cannot silently disagree with the chain about either value.
fn recover_court_progress(
    st: &[u8],
    status: Dispute58Status,
    local_case: CaseKind,
    local_picked: Option<usize>,
) -> Result<(CaseKind, Option<usize>), String> {
    if st.len() != DISPUTE58_STATE_LEN {
        return Err("malformed Dispute58 state length while recovering progress".into());
    }
    let chain_case = CaseKind::from_u8(st[off::CASE_KIND])
        .ok_or_else(|| "malformed Dispute58 CASE_KIND".to_string())?;
    let case_required = matches!(
        status,
        Dispute58Status::WaitingWorkerCoarse
            | Dispute58Status::WaitingPickChunk
            | Dispute58Status::WaitingWorkerFine
            | Dispute58Status::FinePosted
    );
    if case_required && chain_case == CaseKind::Unselected {
        return Err(format!("{status:?} has no selected CASE_KIND"));
    }
    if matches!(
        status,
        Dispute58Status::Uninitialized
            | Dispute58Status::WaitingBStar
            | Dispute58Status::WaitingWorkerY
            | Dispute58Status::WaitingSelectCase
    ) && chain_case != CaseKind::Unselected
    {
        return Err(format!("{status:?} unexpectedly has a selected CASE_KIND"));
    }
    let case_kind = match (local_case, chain_case) {
        (CaseKind::Unselected, chain) => chain,
        (local, chain) if local == chain => local,
        (local, chain) => {
            return Err(format!(
                "local Dispute58 case {local:?} disagrees with on-chain CASE_KIND {chain:?}"
            ))
        }
    };

    let fine_count = st[off::FINE_COUNT] as usize;
    let pick_required = matches!(status, Dispute58Status::WaitingWorkerFine | Dispute58Status::FinePosted);
    if !pick_required && fine_count == 0 {
        if local_picked.is_some() {
            return Err("local picked chunk exists before the on-chain pick".into());
        }
        return Ok((case_kind, None));
    }

    let coarse_count = st[off::COARSE_COUNT] as usize;
    let total_steps = state_u32(st, off::TOTAL_STEPS) as usize;
    let chain_local = state_u32(st, off::PICKED_CHUNK) as usize;
    let chain_picked = global_picked_chunk(st);
    if coarse_count == 0
        || total_steps == 0
        || chain_local >= coarse_count
        || fine_count == 0
        || fine_count > FINE_STEPS
    {
        return Err("malformed Dispute58 picked-chunk state".into());
    }
    let remaining = total_steps.saturating_sub(chain_picked * FINE_STEPS);
    if remaining == 0 || fine_count != remaining.min(FINE_STEPS) {
        return Err("Dispute58 FINE_COUNT is inconsistent with PICKED_CHUNK/TOTAL_STEPS".into());
    }
    if local_picked.is_some_and(|local| local != chain_picked) {
        return Err("local picked chunk disagrees with on-chain PICKED_CHUNK".into());
    }
    Ok((case_kind, Some(chain_picked)))
}

/// Submit one court transaction after checking it fits a legacy packet.
fn court_send<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    log: &mut CourtTxLog,
    ixs: &[Instruction],
    signer: &dyn SolSigner,
    label: &str,
) -> Result<(), DisputeTxError> {
    // new_unsigned reserves every required signature at its full wire width.
    let unsigned = Transaction::new_unsigned(Message::new(ixs, Some(&signer.pubkey())));
    let tx_len = bincode::serialize(&unsigned)
        .map_err(|e| DisputeTxError::Transport(format!("{label}: bincode: {e}")))?
        .len();
    if tx_len > DISPUTE58_LEGACY_TX_MTU {
        return Err(DisputeTxError::Transport(format!(
            "{label}: tx {tx_len} B exceeds {DISPUTE58_LEGACY_TX_MTU} B MTU"
        )));
    }
    exec.submit(ixs, signer).map_err(|e| match e {
        DisputeTxError::Rejected(m) => DisputeTxError::Rejected(format!("{label}: {m}")),
        DisputeTxError::Transport(m) => DisputeTxError::Transport(format!("{label}: {m}")),
    })?;
    log.max_tx_bytes = log.max_tx_bytes.max(tx_len);
    if let Some(last) = ixs.last() {
        log.instructions.push(last.clone());
    }
    Ok(())
}

/// Reconcile the staged v1 receipt upload from the actual job bytes. Writes
/// may be out of order (the SDK emits the last chunk first), so a cursor or
/// a count of locally acknowledged packets cannot establish completeness.
fn ensure_receipt_job<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    log: &mut CourtTxLog,
    program: &Address,
    challenger: &Keypair,
    operator: &Address,
    digest: &[u8; 32],
    attestation: &PqAttestation,
    rows: u8,
) -> Result<(), String> {
    use dreggference_wire::pq_receipt::{decode_write, MldsaJobHeader, MldsaJobKind};

    let owner = challenger.pubkey();
    let job = mldsa_job_pda(program, digest, &owner);
    let writes = ixs_write_mldsa_receipt_job(program, &owner, digest, attestation);
    let rows = rows.clamp(1, MAX_STEP_ROWS);
    // One creation, one repair pass, at most one step per verifier row,
    // then read the terminal state. A stalled observer cannot spin forever.
    let mut opened = false;
    let mut repaired = false;
    for _ in 0..usize::from(MAX_STEP_ROWS) + 3 {
        let Some(data) = exec.account_data(&job)? else {
            if opened {
                return Err("ML-DSA-44 receipt job disappeared".into());
            }
            court_send(
                exec, log, &[ix_open_mldsa_receipt_job(program, &owner, operator, digest)],
                challenger, "OPEN_MLDSA_RECEIPT_JOB",
            )?;
            opened = true;
            continue;
        };
        opened = true;
        let header = MldsaJobHeader::unpack(&data).ok_or("invalid ML-DSA-44 receipt job")?;
        if header.kind != MldsaJobKind::StreamReceipt
            || header.owner != owner.to_bytes()
            || header.operator != operator.to_bytes()
            || header.receipt_digest != *digest
            || header.cluster_genesis != [0; 32]
        {
            return Err("ML-DSA-44 receipt job identity mismatch".into());
        }
        match header.state {
            pq_job_state::REJECTED => return Err("ML-DSA-44 receipt job REJECTED".into()),
            pq_job_state::ACCEPTED => {
                // Atomic jobs retain just the pin. A staged job keeps its
                // payload, even after verification.
                let pin = if data.len() == pq_job::TERMINAL_LEN {
                    data[pq_job::CURSOR..].try_into().unwrap()
                } else {
                    sha256(&[&data[pq_job::PAYLOAD..pq_job::PAYLOAD + attestation.pk.len()]])
                };
                if pin != attestation.pk_hash(sha256) {
                    return Err("accepted ML-DSA-44 receipt job key mismatch".into());
                }
                return Ok(());
            }
            pq_job_state::WRITING | pq_job_state::RUNNING => {
                let payload = &data[pq_job::PAYLOAD..];
                let mut changed = false;
                for write in &writes {
                    let (offset, chunk) = decode_write(&write.data[1..])
                        .ok_or("invalid ML-DSA-44 receipt write")?;
                    if payload[offset..offset + chunk.len()] == *chunk {
                        continue;
                    }
                    if header.state != pq_job_state::WRITING || repaired {
                        return Err("ML-DSA-44 receipt upload differs from signed evidence".into());
                    }
                    court_send(exec, log, std::slice::from_ref(write), challenger, "WRITE_MLDSA_RECEIPT_JOB")?;
                    changed = true;
                }
                if changed {
                    repaired = true;
                    continue; // Read back all bytes before leaving WRITING.
                }
                court_send(
                    exec, log,
                    &[
                        ix_compute_unit_limit(MLDSA_STEP_CU_LIMIT),
                        ix_step_mldsa_receipt_job(program, &owner, operator, digest, rows),
                    ],
                    challenger, "STEP_MLDSA_RECEIPT_JOB",
                )?;
            }
            _ => return Err("unknown ML-DSA-44 receipt job phase".into()),
        }
    }
    Err("ML-DSA-44 receipt job did not reach a verdict".into())
}

/// A competing keeper may have already consumed this turn. Do not
/// suppress a rejected or lost claim unless a fresh read shows progress.
/// The caller checks the full case identity before acting on that read.
fn claim_court_timeout<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    log: &mut CourtTxLog,
    court: &Address,
    pda: &Address,
    signer: &Keypair,
    waiting: Dispute58Status,
) -> Result<Option<Vec<u8>>, String> {
    match court_send(
        exec, log, &[ix_d58_claim_timeout(court, pda, &signer.pubkey())],
        signer, "CLAIM_TIMEOUT",
    ) {
        Ok(()) => Ok(None),
        Err(error) => {
            if let Ok(Some(data)) = exec.account_data(pda) {
                if check_state_magic(&data).is_ok_and(|status| status != waiting) {
                    return Ok(Some(data));
                }
            }
            Err(error.into())
        }
    }
}

fn court_state<E: DisputeTxExecutor + ?Sized>(exec: &E, pda: &Address) -> Result<Vec<u8>, String> {
    exec.account_data(pda)?
        .ok_or_else(|| "missing Dispute58 PDA account".to_string())
}

/// Poll the case until it leaves `waiting` or the round's deadline has passed; returns the last
/// state read.
fn await_court_round<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    pda: &Address,
    waiting: Dispute58Status,
) -> Result<Vec<u8>, String> {
    loop {
        let st = court_state(&*exec, pda)?;
        if check_state_magic(&st).ok() != Some(waiting) {
            return Ok(st);
        }
        let deadline = state_u64(&st, off::DEADLINE_SLOT);
        let now = exec.current_slot()?;
        if now > deadline {
            return Ok(st);
        }
        exec.wait_until_slot(now.saturating_add(COURT_POLL_SLOTS).min(deadline.saturating_add(1)))?;
    }
}

/// A single window can end before the final step. Compute the complete
/// column total directly without allocating an additional prefix vector.
fn complete_dot_total(dots: &[u64]) -> Option<u64> {
    dots.iter().copied().reduce(addq58)
}

/// Apply the same defense and window schedule as the executor. A large
/// case picks a super-chunk first, then a chunk inside that window.
#[allow(clippy::too_many_arguments)]
fn local_coarse_rounds(
    proc: &mut Dispute58CourtProcessor,
    challenge: &StreamDisputeChallenger<'_>,
    defense: &StreamWorkerDefense,
    strategy: WorkerCourtStrategy,
    court: &Address,
    pda: &Address,
    worker: &Address,
    challenger: &Address,
) -> Result<Option<(Vec<u64>, usize)>, String> {
    let st = proc.state();
    let row = state_u32(st, off::ROW_T) as usize;
    let col = state_u32(st, off::COL_J) as usize;
    let case = CaseKind::from_u8(st[off::CASE_KIND]).ok_or("invalid court case")?;
    let step = match strategy {
        WorkerCourtStrategy::BestDefense { lie_step } => lie_step,
        _ => 0,
    };
    let dots = court_worker_dots(defense, challenge.model, st, Some(step))?;
    loop {
        let st = proc.state();
        let (prefix, coarse) =
            build_prefix_coarse_window_q58(&dots, st[off::COARSE_LEVEL], st[off::SUPER_CHUNK]);
        proc.advance_slot(1);
        proc.execute(&ix_d58_worker_post_coarse(court, pda, worker, &coarse), worker)
            .map_err(|e| format!("WORKER_POST_COARSE failed: {e:?}"))?;
        if proc.status() == Some(Dispute58Status::SlashWorker) {
            return Ok(None);
        }
        let pick = challenge.pick_bad_chunk_args(proc.state(), case, row, col)
            .map_or(0, |(index, _)| index);
        proc.advance_slot(1);
        proc.execute(&ix_d58_challenger_pick_chunk(court, pda, challenger, pick as u32), challenger)
            .map_err(|e| format!("CHALLENGER_PICK_CHUNK failed: {e:?}"))?;
        match proc.status() {
            Some(Dispute58Status::WaitingWorkerCoarse) => continue,
            Some(Dispute58Status::WaitingWorkerFine) => {
                return Ok(Some((prefix, global_picked_chunk(proc.state()))));
            }
            other => return Err(format!("unexpected status after chunk pick: {other:?}")),
        }
    }
}

/// The court fixes both the row offset and the geometry for shifted
/// openings. The executor and the single-root local driver share this map.
fn shifted_court_dots(st: &[u8], column: &[u64], ksk: &[u64]) -> Result<Vec<u64>, String> {
    let shift = read_case_a_shift(st)
        .map_err(|e| format!("read_case_a_shift: {e:?}"))?
        .ok_or("missing BSGS shift")?;
    let row = state_u32(st, off::ROW_T) as usize;
    let absolute = shift.slice_offset.checked_add(row).ok_or("BSGS row overflow")?;
    case_a_shifted_step_dots(column, ksk, shift.ring_n, shift.d_feat, absolute)
        .ok_or_else(|| "case_a_shifted_step_dots failed".to_string())
}

/// The worker's per-step dot products for the cell and case recorded in the case state `st`.
/// `lie_step = Some(s)` models a worker defending a wrong committed value: the gap to the court's
/// `TARGET_VAL` is hidden in step `s % total_steps`, forcing the full two-round adjudication.
fn court_worker_dots(
    defense: &StreamWorkerDefense,
    model: &StreamModelCommitments,
    st: &[u8],
    lie_step: Option<usize>,
) -> Result<Vec<u64>, String> {
    let row_t = state_u32(st, off::ROW_T) as usize;
    let col_j = state_u32(st, off::COL_J) as usize;
    if row_t >= defense.m_rows || col_j >= model.dim_n {
        return Err(format!("disputed cell ({row_t}, {col_j}) is outside the worker's defense"));
    }
    let mut dots = match CaseKind::from_u8(st[off::CASE_KIND]) {
        Some(CaseKind::CaseBMatmul) => defense
            .case_b_dots(row_t, &model.w_col_blocks[col_j], model.scale_mode, model.scale_shift_s)
            .ok_or_else(|| "case_b_dots failed".to_string())?,
        Some(CaseKind::CaseAPacking) => {
            if read_case_a_shift(st).map_err(|e| format!("read_case_a_shift: {e:?}"))?.is_some() {
                let ksk_row = defense.ksk_rows.first().ok_or("missing BSGS shared ksk_row0 in defense")?;
                shifted_court_dots(st, &model.h_cols[col_j], ksk_row)?
            } else {
                defense
                    .case_a_dots(row_t, &model.h_cols[col_j])
                    .ok_or_else(|| "case_a_dots failed".to_string())?
            }
        }
        _ => return Err("Dispute58 case has no selected case kind".into()),
    };
    if let Some(lie_step) = lie_step {
        // A level-zero window ends after one super-chunk. Bind the lie
        // to the full target even when the court first asks for level one.
        let total = complete_dot_total(&dots).ok_or("empty worker dot product")?;
        let delta = subq58(state_u64(st, off::TARGET_VAL), total);
        if delta != 0 {
            let idx = lie_step % dots.len();
            dots[idx] = addq58(dots[idx], delta);
        }
    }
    Ok(dots)
}

/// Send the worker's answer to the round `status` of the case state `st`.
#[allow(clippy::too_many_arguments)]
fn worker_court_move<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    log: &mut CourtTxLog,
    court_id: &Address,
    pda: &Address,
    worker: &dyn SolSigner,
    defense: &StreamWorkerDefense,
    model: &StreamModelCommitments,
    st: &[u8],
    status: Dispute58Status,
    lie_step: Option<usize>,
) -> Result<(), String> {
    let worker_addr = worker.pubkey();
    match status {
        Dispute58Status::WaitingWorkerY => {
            let row_t = state_u32(st, off::ROW_T) as usize;
            let col_j = state_u32(st, off::COL_J) as usize;
            let (y_val, open_y_raw) = defense
                .open_y_args(row_t, col_j)
                .ok_or_else(|| "open_y_args failed".to_string())?;
            court_send(
                exec,
                log,
                &[ix_d58_worker_open_y(court_id, pda, &worker_addr, y_val, &open_y_raw[8..])],
                worker,
                "WORKER_OPEN_Y",
            )?;
        }
        Dispute58Status::WaitingWorkerCoarse => {
            let dots = court_worker_dots(defense, model, st, lie_step)?;
            let (_, coarse) =
                build_prefix_coarse_window_q58(&dots, st[off::COARSE_LEVEL], st[off::SUPER_CHUNK]);
            court_send(
                exec,
                log,
                &[ix_d58_worker_post_coarse(court_id, pda, &worker_addr, &coarse)],
                worker,
                "WORKER_POST_COARSE",
            )?;
        }
        Dispute58Status::WaitingWorkerFine => {
            let dots = court_worker_dots(defense, model, st, lie_step)?;
            let (prefix, _) = build_prefix_coarse_window_q58(&dots, 0, 0);
            let c_star = global_picked_chunk(st);
            let (fine, _) = StreamWorkerDefense::post_fine_args(&prefix, dots.len(), c_star);
            court_send(
                exec,
                log,
                &[ix_d58_worker_post_fine(court_id, pda, &worker_addr, &fine)],
                worker,
                "WORKER_POST_FINE",
            )?;
        }
        other => return Err(format!("{other:?} is not a worker round")),
    }
    Ok(())
}

/// The verdict recorded in a closed case's `DRGD58CL` tombstone.
fn tombstone_verdict(st: &[u8]) -> Option<Verdict> {
    if st.len() != DISPUTE58_TOMBSTONE_LEN || st[..8] != DISPUTE58_CLOSED_MAGIC {
        return None;
    }
    match Dispute58Status::from_u8(st[8]) {
        Some(Dispute58Status::SlashWorker) => Some(Verdict::SlashWorker),
        Some(Dispute58Status::ExonerateWorker) => Some(Verdict::ExonerateWorker),
        _ => None,
    }
}

/// Outcome of one non-blocking worker defense step ([`step_dispute58_with_executor`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DefenseStepOutcome {
    /// The case reached a terminal verdict (`ExonerateWorker` or `SlashWorker`).
    Decided(Verdict),
    /// The worker submitted its current move or claimed an expired challenger timeout; the
    /// watcher will revisit the case on the next scan once the challenger reacts.
    Progressed,
    /// The case is waiting on a remote challenger whose round deadline has not yet elapsed; the
    /// defense thread exits immediately so stalled challengers cannot starve ready worker turns.
    WaitingChallenger { deadline_slot: u64 },
}

/// Non-blocking single-turn worker step for background court watchers: answers the worker's
/// current move immediately or claims an already-expired challenger timeout, and returns
/// [`DefenseStepOutcome::WaitingChallenger`] without sleeping whenever a remote challenger still
/// holds the turn before `deadline_slot`.
pub fn step_dispute58_with_executor<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    court_id: Address,
    pda: Address,
    worker: &dyn SolSigner,
    defense: &StreamWorkerDefense,
    model: &StreamModelCommitments,
) -> Result<DefenseStepOutcome, String> {
    let worker_addr = worker.pubkey();
    let mut log = CourtTxLog::default();
    let st = court_state(&*exec, &pda)?;
    if let Some(verdict) = tombstone_verdict(&st) {
        return Ok(DefenseStepOutcome::Decided(verdict));
    }
    let status = check_state_magic(&st).map_err(|e| format!("{e:?}"))?;
    if st[off::WORKER..off::WORKER + 32] != worker_addr.to_bytes() {
        return Err("Dispute58 case names a different worker".into());
    }
    match status {
        Dispute58Status::SlashWorker => Ok(DefenseStepOutcome::Decided(Verdict::SlashWorker)),
        Dispute58Status::ExonerateWorker => Ok(DefenseStepOutcome::Decided(Verdict::ExonerateWorker)),
        Dispute58Status::WaitingWorkerY
        | Dispute58Status::WaitingWorkerCoarse
        | Dispute58Status::WaitingWorkerFine => {
            worker_court_move(
                exec,
                &mut log,
                &court_id,
                &pda,
                worker,
                defense,
                model,
                &st,
                status,
                None,
            )?;
            let st_after = court_state(&*exec, &pda)?;
            if let Some(verdict) = tombstone_verdict(&st_after) {
                return Ok(DefenseStepOutcome::Decided(verdict));
            }
            match check_state_magic(&st_after).ok() {
                Some(Dispute58Status::SlashWorker) => {
                    Ok(DefenseStepOutcome::Decided(Verdict::SlashWorker))
                }
                Some(Dispute58Status::ExonerateWorker) => {
                    Ok(DefenseStepOutcome::Decided(Verdict::ExonerateWorker))
                }
                _ => Ok(DefenseStepOutcome::Progressed),
            }
        }
        _ => {
            let deadline_slot = u64::from_le_bytes(
                st[off::DEADLINE_SLOT..off::DEADLINE_SLOT + 8]
                    .try_into()
                    .map_err(|_| "malformed Dispute58 deadline_slot".to_string())?,
            );
            let now = exec.current_slot()?;
            if now <= deadline_slot {
                return Ok(DefenseStepOutcome::WaitingChallenger { deadline_slot });
            }
            match court_send(
                exec,
                &mut log,
                &[ix_d58_claim_timeout(&court_id, &pda, &worker_addr)],
                worker,
                "CLAIM_TIMEOUT(challenger round)",
            ) {
                Ok(()) | Err(DisputeTxError::Rejected(_)) => {}
                Err(e) => return Err(e.into()),
            }
            let st_after = court_state(&*exec, &pda)?;
            if let Some(verdict) = tombstone_verdict(&st_after) {
                return Ok(DefenseStepOutcome::Decided(verdict));
            }
            match check_state_magic(&st_after).ok() {
                Some(Dispute58Status::SlashWorker) => {
                    Ok(DefenseStepOutcome::Decided(Verdict::SlashWorker))
                }
                Some(Dispute58Status::ExonerateWorker) => {
                    Ok(DefenseStepOutcome::Decided(Verdict::ExonerateWorker))
                }
                _ => Ok(DefenseStepOutcome::Progressed),
            }
        }
    }
}

/// Worker side of a case another process opened against `worker`: answer every worker round of
/// the case at `pda` from `defense` and the public `model` commitments, and claim the timeout of a
/// round the challenger lets expire. Returns the verdict once the case is decided.
pub fn defend_dispute58_with_executor<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    court_id: Address,
    pda: Address,
    worker: &dyn SolSigner,
    defense: &StreamWorkerDefense,
    model: &StreamModelCommitments,
) -> Result<Verdict, String> {
    let worker_addr = worker.pubkey();
    let mut log = CourtTxLog::default();
    for _ in 0..COURT_MAX_TURNS {
        let st = court_state(&*exec, &pda)?;
        if let Some(verdict) = tombstone_verdict(&st) {
            return Ok(verdict);
        }
        let status = check_state_magic(&st).map_err(|e| format!("{e:?}"))?;
        if st[off::WORKER..off::WORKER + 32] != worker_addr.to_bytes() {
            return Err("Dispute58 case names a different worker".into());
        }
        match status {
            Dispute58Status::SlashWorker => return Ok(Verdict::SlashWorker),
            Dispute58Status::ExonerateWorker => return Ok(Verdict::ExonerateWorker),
            Dispute58Status::WaitingWorkerY
            | Dispute58Status::WaitingWorkerCoarse
            | Dispute58Status::WaitingWorkerFine => {
                worker_court_move(exec, &mut log, &court_id, &pda, worker, defense, model, &st, status, None)?
            }
            _ => {
                let st_now = await_court_round(exec, &pda, status)?;
                if check_state_magic(&st_now).ok() == Some(status) {
                    // The challenger's round expired. Anyone may claim it, so losing the race to
                    // another claimant is not an error.
                    match court_send(
                        exec,
                        &mut log,
                        &[ix_d58_claim_timeout(&court_id, &pda, &worker_addr)],
                        worker,
                        "CLAIM_TIMEOUT(challenger round)",
                    ) {
                        Ok(()) | Err(DisputeTxError::Rejected(_)) => {}
                        Err(e) => return Err(e.into()),
                    }
                }
            }
        }
    }
    Err("Dispute58 court did not reach a verdict".into())
}

/// `OP_CLOSE_DISPUTE` a decided case. A bond-direct case passes its bond record as
/// `source_record` and closes only once that record is settled or released. Returns the
/// `DRGD58CL` tombstone the court leaves, or `None` when it closed the account outright (a
/// bond-direct exoneration).
pub fn close_dispute58_with_executor<E: DisputeTxExecutor + ?Sized>(
    exec: &mut E,
    court_id: &Address,
    pda: &Address,
    challenger: &Keypair,
    worker: &Address,
    source_record: Option<&Address>,
) -> Result<Option<[u8; DISPUTE58_TOMBSTONE_LEN]>, String> {
    let close_ix = ix_d58_close_dispute(court_id, pda, &challenger.pubkey(), worker, source_record);
    exec.submit(&[close_ix], challenger)
        .map_err(|e| format!("CLOSE_DISPUTE: {e}"))?;
    Ok(exec
        .account_data(pda)?
        .and_then(|d| <[u8; DISPUTE58_TOMBSTONE_LEN]>::try_from(d.as_slice()).ok()))
}

fn decode_fault_kind(b: u8) -> Option<FaultKind> {
    match b {
        0 => Some(FaultKind::None),
        1 => Some(FaultKind::WorkerTimeoutY),
        2 => Some(FaultKind::WorkerTimeoutCoarse),
        3 => Some(FaultKind::WorkerTimeoutFine),
        4 => Some(FaultKind::BoundaryFault),
        5 => Some(FaultKind::ContinuityFault),
        6 => Some(FaultKind::CaseBStepFault),
        7 => Some(FaultKind::CaseAStepFault),
        8 => Some(FaultKind::ChallengerTimeoutBStar),
        9 => Some(FaultKind::ChallengerTimeoutCase),
        10 => Some(FaultKind::ChallengerTimeoutPick),
        11 => Some(FaultKind::ChallengerTimeoutStep),
        _ => None,
    }
}

/// Final verdict emitted by the 2-round `(Coarse, Fine)` `Dispute58` court.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verdict {
    SlashWorker,
    ExonerateWorker,
}

/// Worker strategy during interactive `Dispute58` court adjudication.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WorkerCourtStrategy {
    /// Worker answers every round; if its committed `TARGET_VAL` diverges from the honest dot
    /// product, hides the discrepancy at `lie_step % total_steps` to force full 2-round
    /// `(Coarse, Fine)` single-step adjudication.
    BestDefense { lie_step: usize },
    /// Worker withholds `OP_WORKER_OPEN_Y` (slashed via `WorkerTimeoutY`).
    WithholdY,
    /// Worker opens `Y`, then withholds `OP_WORKER_POST_COARSE` (slashed via `WorkerTimeoutCoarse`).
    WithholdCoarse,
    /// Worker posts coarse sums, then withholds `OP_WORKER_POST_FINE` (slashed via `WorkerTimeoutFine`).
    WithholdFine,
}

/// Independently trusted identity and dimensions a signed stream receipt must carry. Callers must
/// construct this from their pinned worker/configuration and requested projection, never from the
/// receipt being admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ReceiptExpectation<W> {
    pub worker: W,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub m_rows: u32,
}

pub type StreamReceiptExpectation = ReceiptExpectation<[u8; 32]>;
pub type Ed448StreamReceiptExpectation = ReceiptExpectation<Ed448VerifyingKey>;

/// Complete `Dispute58`-admissible evidence bundle captured during a confidential `StreamReinsPIRe`
/// inference projection (`DirectStreamSketch` pre-decrypt rejection at `sk_reads == 0`, or optional
/// honest audit capture).
#[derive(Clone)]
pub struct PendingDispute58Evidence {
    pub weight_name: String,
    pub layer_id: u64,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub query_index: usize,
    /// Secret-key reads observed on this projection (`0` on every rejected projection!).
    pub sk_reads_at_capture: u64,
    /// Rejection reason when pre-decrypt verification failed (`None` for honest audit captures).
    pub reject_reason: Option<StreamReject>,
    /// Client-signed `DRGCHN/QAUTH/v1` pre-execution authorization.
    pub auth: SignedStreamQueryAuth,
    /// Worker-signed `DRGCHN/SRCPT/v1` + `DRGCHN/SATTS/v1` canonical 58-bit receipt.
    pub receipt: SignedStreamReceipt,
    /// Exact 58-bit ciphertext query `B_in` (zero client secrets).
    pub query: StreamQuery,
    /// Exact per-row KSK upload `ksk_b` (zero client secrets).
    pub ksk_upload: Vec<KskUpload>,
    /// Worker's `b*` response (zero client secrets).
    pub response: StreamResponse,
    /// Optional worker-side defense state (present for in-process / interactive worker runs;
    /// `None` if a remote worker withholds `Y`, triggering `WorkerTimeoutY`).
    pub worker_defense: Option<StreamWorkerDefense>,
}

impl std::fmt::Debug for PendingDispute58Evidence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PendingDispute58Evidence")
            .field("weight_name", &self.weight_name)
            .field("layer_id", &self.layer_id)
            .field("model_id", &self.model_id)
            .field("matrix_idx", &self.matrix_idx)
            .field("query_index", &self.query_index)
            .field("sk_reads_at_capture", &self.sk_reads_at_capture)
            .field("reject_reason", &self.reject_reason)
            .field("m_rows", &self.query.rows)
            .field("dim_k", &self.query.k)
            .field("dim_n", &self.response.n_cols)
            .field("seq", &self.auth.seq)
            .field("has_worker_defense", &self.worker_defense.is_some())
            .finish()
    }
}

/// Portable JSON-serializable summary of a [`PendingDispute58Evidence`] bundle for CLI / watcher export.
#[derive(Clone, Debug, PartialEq, Eq, Serialize, Deserialize)]
pub struct PendingDispute58Summary {
    pub weight_name: String,
    pub layer_id: u64,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub query_index: usize,
    pub m_rows: u32,
    pub dim_k: u32,
    pub dim_n: u32,
    pub sk_reads_at_capture: u64,
    pub rejected: bool,
    pub channel_hex: String,
    pub worker_hex: String,
    pub client_pubkey_hex: String,
    pub seq: u64,
    pub min_slot: u64,
    pub issued_slot: u64,
    pub fee: u64,
    pub query_root_hex: String,
    pub ksk_root_hex: String,
    pub y_root_hex: String,
    pub b_star_root_hex: String,
    pub receipt_digest_hex: String,
    pub worker_sig_hex: String,
    pub qauth_sig_hex: String,
}

fn hex_bytes(b: &[u8]) -> String {
    b.iter().map(|x| format!("{x:02x}")).collect()
}

impl PendingDispute58Evidence {
    /// Strict cryptographic admissibility check before opening an on-chain `Dispute58` case:
    /// verifies worker signature, client `QAUTH` signature, `(query_root, ksk_root, b_star_root)`
    /// parity with `(query, ksk_upload, response)`, slot freshness, and exact 2-signature Solana
    /// `Ed25519SigVerify` precompile coverage (`ix_stream_receipt_sig`).
    pub fn verify_admissibility(
        &self,
        expected: &StreamReceiptExpectation,
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), String> {
        let r = &self.receipt.receipt;
        if self.model_id != expected.model_id || self.matrix_idx != expected.matrix_idx {
            return Err("evidence model_id/matrix_idx mismatch against independent expectation".into());
        }
        if (r.worker, r.model_id, r.matrix_idx, r.m_rows)
            != (expected.worker, expected.model_id, expected.matrix_idx, expected.m_rows)
        {
            return Err("receipt worker/model_id/matrix_idx/m_rows mismatch against independent expectation".into());
        }
        self.receipt
            .verify_against_client_auth(&self.auth, &self.response, observed_slot, max_skew)
            .map_err(|e| e.to_string())?;
        let q_root = self
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical query residues in evidence".to_string())?;
        if q_root != self.auth.query_root {
            return Err("evidence query_root mismatch against signed QAUTH".into());
        }
        let k_root = ksk_upload_dispute58_root(&self.ksk_upload)
            .ok_or_else(|| "non-canonical KSK residues in evidence".to_string())?;
        if k_root != self.auth.ksk_root {
            return Err("evidence ksk_root mismatch against signed QAUTH".into());
        }
        let ed_ix = ix_stream_receipt_sig(
            &self.receipt.receipt,
            &self.receipt.worker_sig,
            &self.auth.client_pubkey,
            self.auth.min_slot,
            &self.auth.signature,
        );
        let expected_attest = stream_attest_message(&self.receipt.digest());
        let expected_qauth = self.auth.message();
        if !ed25519_ix_covers(
            &ed_ix.data,
            &[
                (&self.receipt.receipt.worker, &expected_attest),
                (&self.auth.client_pubkey, &expected_qauth),
            ],
        ) {
            return Err("ix_stream_receipt_sig failed 2-signature Ed25519 precompile check".into());
        }
        Ok(())
    }

    /// Construct a [`StreamDisputeChallenger`] for this evidence against public `(W, H'_W)` commitments.
    pub fn challenger<'a>(
        &self,
        model: &'a StreamModelCommitments,
    ) -> Result<StreamDisputeChallenger<'a>, String> {
        StreamDisputeChallenger::new(model, &self.query, &self.ksk_upload, &self.response)
    }

    /// Export a JSON-serializable summary carrying all signed roots and Ed25519 signatures.
    pub fn to_summary(&self) -> PendingDispute58Summary {
        let r = &self.receipt.receipt;
        PendingDispute58Summary {
            weight_name: self.weight_name.clone(),
            layer_id: self.layer_id,
            model_id: self.model_id,
            matrix_idx: self.matrix_idx,
            query_index: self.query_index,
            m_rows: r.m_rows,
            dim_k: self.query.k as u32,
            dim_n: self.response.n_cols as u32,
            sk_reads_at_capture: self.sk_reads_at_capture,
            rejected: self.reject_reason.is_some(),
            channel_hex: hex_bytes(&r.tab),
            worker_hex: hex_bytes(&r.worker),
            client_pubkey_hex: hex_bytes(&self.auth.client_pubkey),
            seq: r.seq,
            min_slot: self.auth.min_slot,
            issued_slot: r.issued_slot,
            fee: r.fee,
            query_root_hex: hex_bytes(&r.query_root),
            ksk_root_hex: hex_bytes(&r.ksk_root),
            y_root_hex: hex_bytes(&r.y_root),
            b_star_root_hex: hex_bytes(&r.b_star_root),
            receipt_digest_hex: hex_bytes(&self.receipt.digest()),
            worker_sig_hex: hex_bytes(&self.receipt.worker_sig),
            qauth_sig_hex: hex_bytes(&self.auth.signature),
        }
    }
}

/// Complete record of a finalized 2-round `(Coarse, Fine)` `Dispute58` court execution.
#[derive(Clone, Debug)]
pub struct Dispute58CourtOutcome {
    pub verdict: Verdict,
    pub status: Dispute58Status,
    pub fault_kind: FaultKind,
    pub case_kind: CaseKind,
    pub row_t: usize,
    pub col_j: usize,
    pub picked_chunk: Option<usize>,
    pub resolved_step_local: Option<usize>,
    pub resolved_step_global: Option<usize>,
    pub tx_count: usize,
    pub max_tx_bytes: usize,
    pub onchain_state: Vec<u8>,
    pub tombstone: [u8; DISPUTE58_TOMBSTONE_LEN],
    pub instructions: Vec<Instruction>,
}

/// Exact in-process mirror of the `#![no_std]` `dreggference-col-dispute` SBF processor:
/// decodes real `dreggference_sdk::ix_d58_*` instructions byte-for-byte, enforces canonical
/// `dispute58_pda` derivation, role-signer authorization, Solana legacy `1,232 B` MTU ceiling,
/// every `#![no_std]` `dreggference_wire::col_dispute::dispute58` transition, and permanent
/// `16 B` `DRGD58CL` tombstone creation on `OP_CLOSE_DISPUTE`.
pub struct Dispute58CourtProcessor {
    court_id: Address,
    pda: Option<Address>,
    state: Vec<u8>,
    closed_tombstone: Option<[u8; DISPUTE58_TOMBSTONE_LEN]>,
    slot: u64,
    max_tx_bytes: usize,
    instructions: Vec<Instruction>,
}

impl Dispute58CourtProcessor {
    pub fn new(court_id: Address, start_slot: u64) -> Self {
        Self {
            court_id,
            pda: None,
            state: vec![0u8; DISPUTE58_STATE_LEN],
            closed_tombstone: None,
            slot: start_slot,
            max_tx_bytes: 0,
            instructions: Vec::new(),
        }
    }

    pub fn advance_slot(&mut self, delta: u64) {
        self.slot = self.slot.saturating_add(delta);
    }

    pub fn state(&self) -> &[u8] {
        &self.state
    }

    pub fn status(&self) -> Option<Dispute58Status> {
        check_state_magic(&self.state).ok()
    }

    pub fn fault_kind(&self) -> Option<FaultKind> {
        let _ = check_state_magic(&self.state).ok()?;
        match self.state[off::FAULT_KIND] {
            0 => Some(FaultKind::None),
            1 => Some(FaultKind::WorkerTimeoutY),
            2 => Some(FaultKind::WorkerTimeoutCoarse),
            3 => Some(FaultKind::WorkerTimeoutFine),
            4 => Some(FaultKind::BoundaryFault),
            5 => Some(FaultKind::ContinuityFault),
            6 => Some(FaultKind::CaseBStepFault),
            7 => Some(FaultKind::CaseAStepFault),
            8 => Some(FaultKind::ChallengerTimeoutBStar),
            9 => Some(FaultKind::ChallengerTimeoutCase),
            10 => Some(FaultKind::ChallengerTimeoutPick),
            11 => Some(FaultKind::ChallengerTimeoutStep),
            _ => None,
        }
    }

    pub fn closed_tombstone(&self) -> Option<[u8; DISPUTE58_TOMBSTONE_LEN]> {
        self.closed_tombstone
    }

    pub fn max_tx_bytes(&self) -> usize {
        self.max_tx_bytes
    }

    pub fn instructions_executed(&self) -> &[Instruction] {
        &self.instructions
    }

    fn require_role(&self, ix: &Instruction, signer: &Address, role_offset: usize) -> Result<(), Dispute58Error> {
        if self.closed_tombstone.is_some() {
            return Err(Dispute58Error::InvalidState);
        }
        let Some(pda) = self.pda else {
            return Err(Dispute58Error::InvalidState);
        };
        if ix.accounts.len() < 2
            || ix.accounts[0].pubkey != pda
            || ix.accounts[1].pubkey != *signer
            || !ix.accounts[1].is_signer
        {
            return Err(Dispute58Error::MalformedData);
        }
        let _ = check_state_magic(&self.state)?;
        if signer.as_ref() != &self.state[role_offset..role_offset + 32] {
            return Err(Dispute58Error::InvalidState);
        }
        Ok(())
    }

    /// Execute a standalone `OP_OPEN_DISPUTE` transaction `[ed25519_ix, open_ix]` signed by
    /// `challenger`, enforcing worker Ed25519 signature verification over `DRGD58OP1` statement.
    pub fn execute_standalone_open(
        &mut self,
        ed25519_ix: &Instruction,
        open_ix: &Instruction,
        signer: &Address,
    ) -> Result<(), Dispute58Error> {
        if self.pda.is_some() || self.closed_tombstone.is_some() {
            return Err(Dispute58Error::InvalidState);
        }
        if open_ix.program_id != self.court_id || ed25519_ix.program_id != ed25519_program_address()
        {
            return Err(Dispute58Error::MissingWorkerSignature);
        }
        let msg = Message::new(&[ed25519_ix.clone(), open_ix.clone()], Some(signer));
        let tx = Transaction::new_unsigned(msg);
        let tx_len = bincode::serialize(&tx)
            .map_err(|_| Dispute58Error::MalformedData)?
            .len();
        if tx_len > DISPUTE58_LEGACY_TX_MTU {
            return Err(Dispute58Error::MalformedData);
        }
        let (&opcode, args) = open_ix
            .data
            .split_first()
            .ok_or(Dispute58Error::MalformedData)?;
        if opcode != d58_op::OPEN_DISPUTE
            || open_ix.accounts.len() != 4
            || open_ix.accounts[0].pubkey != *signer
            || !open_ix.accounts[0].is_signer
            || open_ix.accounts[2].pubkey != system_program::ID
            || open_ix.accounts[3].pubkey != instructions_sysvar_address()
            || args.len() < 291
            || args[0] != 1
        {
            return Err(Dispute58Error::MalformedData);
        }
        let worker: [u8; 32] = args[35..67].try_into().unwrap();
        if signer.as_array() == &worker {
            return Err(Dispute58Error::MalformedData);
        }
        let open_body: &[u8; OPEN_STMT_BODY_LEN] = args[1..275].try_into().unwrap();
        let expected_msg = open_statement_message(sha256v, self.court_id.as_array(), open_body);
        let sig_bytes = extract_open_ed25519_sig(
            &ed25519_ix.data,
            &worker,
            &expected_msg,
            1,
            |b| ed25519_y_is_canonical(b) && *b != [0u8; 32],
        )
        .ok_or(Dispute58Error::MissingWorkerSignature)?;
        let vk = VerifyingKey::from_bytes(&worker)
            .map_err(|_| Dispute58Error::MissingWorkerSignature)?;
        vk.verify_strict(&expected_msg, &Signature::from_bytes(sig_bytes))
            .map_err(|_| Dispute58Error::MissingWorkerSignature)?;
        self.apply_open_inner(None, [0u8; 32], open_ix, signer, args, tx_len)
    }

    /// Execute a program-authenticated `OP_OPEN_FROM_PROGRAM` CPI open (`source_program` has
    /// already verified the worker's signed receipt and model registry `scale_mode`).
    pub fn execute_open_from_program(
        &mut self,
        source_program: &Address,
        open_ix: &Instruction,
        signer: &Address,
    ) -> Result<(), Dispute58Error> {
        if self.pda.is_some() || self.closed_tombstone.is_some() {
            return Err(Dispute58Error::InvalidState);
        }
        if open_ix.program_id != self.court_id {
            return Err(Dispute58Error::MalformedData);
        }
        let msg = Message::new(&[open_ix.clone()], Some(signer));
        let tx = Transaction::new_unsigned(msg);
        let tx_len = bincode::serialize(&tx)
            .map_err(|_| Dispute58Error::MalformedData)?
            .len();
        if tx_len > DISPUTE58_LEGACY_TX_MTU {
            return Err(Dispute58Error::MalformedData);
        }
        let (&opcode, args) = open_ix
            .data
            .split_first()
            .ok_or(Dispute58Error::MalformedData)?;
        if opcode != d58_op::OPEN_FROM_PROGRAM
            || open_ix.accounts.len() != 4
            || open_ix.accounts[0].pubkey != *signer
            || !open_ix.accounts[0].is_signer
            || !open_ix.accounts[2].is_signer
            || open_ix.accounts[3].pubkey != system_program::ID
            || args.len() < 291
            || args[0] != 1
        {
            return Err(Dispute58Error::MalformedData);
        }
        let source_rec = *open_ix.accounts[2].pubkey.as_array();
        self.apply_open_inner(Some(source_program), source_rec, open_ix, signer, args, tx_len)
    }

    fn apply_open_inner(
        &mut self,
        source_program: Option<&Address>,
        source_record: [u8; 32],
        ix: &Instruction,
        signer: &Address,
        args: &[u8],
        tx_len: usize,
    ) -> Result<(), Dispute58Error> {
        let scale_mode = ScaleMode::from_u8(args[1]).ok_or(Dispute58Error::MalformedData)?;
        let scale_shift_s = args[2] as i8;
        let receipt_digest: [u8; 32] = args[3..35].try_into().unwrap();
        let worker: [u8; 32] = args[35..67].try_into().unwrap();
        if signer.as_array() == &worker {
            return Err(Dispute58Error::MalformedData);
        }
        let w_matrix_root: [u8; 32] = args[67..99].try_into().unwrap();
        let h_matrix_root: [u8; 32] = args[99..131].try_into().unwrap();
        let query_root: [u8; 32] = args[131..163].try_into().unwrap();
        let ksk_root: [u8; 32] = args[163..195].try_into().unwrap();
        let y_root: [u8; 32] = args[195..227].try_into().unwrap();
        let b_star_root: [u8; 32] = args[227..259].try_into().unwrap();
        let raw_m_rows = u32::from_le_bytes(args[259..263].try_into().unwrap());
        let (active_rows, _) = decode_packed_m_rows(raw_m_rows)?;
        let dim_k = u32::from_le_bytes(args[263..267].try_into().unwrap());
        let dim_n = u32::from_le_bytes(args[267..271].try_into().unwrap());
        let case_a_len = u32::from_le_bytes(args[271..275].try_into().unwrap());
        let row_t = u32::from_le_bytes(args[275..279].try_into().unwrap());
        let col_j = u32::from_le_bytes(args[279..283].try_into().unwrap());
        let b_star_val = u64::from_le_bytes(args[283..291].try_into().unwrap());

        verify_b_star_opening(
            sha256v,
            &b_star_root,
            active_rows,
            dim_n,
            row_t,
            col_j,
            b_star_val,
            &args[291..],
        )?;
        let worker_addr = Address::new_from_array(worker);
        let open_body: &[u8; OPEN_STMT_BODY_LEN] = args[1..275].try_into().unwrap();
        let (derived, bump) = match source_program {
            Some(src_prog) => dispute58_program_pda(
                &self.court_id,
                src_prog,
                &worker_addr,
                &receipt_digest,
                signer,
            ),
            None => {
                let standalone_seed = standalone_open_seed_digest(sha256v, open_body);
                dispute58_pda(&self.court_id, &worker_addr, &standalone_seed)
            }
        };
        if ix.accounts[1].pubkey != derived {
            return Err(Dispute58Error::MalformedData);
        }
        init_dispute_state(
            &mut self.state,
            &OpenDisputeParams {
                bump,
                scale_mode,
                scale_shift_s,
                receipt_digest,
                worker,
                challenger: *signer.as_array(),
                source_record,
                w_matrix_root,
                h_matrix_root,
                query_root,
                ksk_root,
                y_root,
                b_star_root,
                m_rows: raw_m_rows,
                dim_k,
                dim_n,
                case_a_len,
            },
            Some((row_t, col_j, b_star_val)),
            self.slot,
        )?;
        self.pda = Some(derived);
        self.max_tx_bytes = self.max_tx_bytes.max(tx_len);
        self.instructions.push(ix.clone());
        Ok(())
    }

    /// Execute one canonical `dreggference-col-dispute` `Instruction` signed by `signer`.
    /// Standalone `OP_OPEN_DISPUTE` MUST use [`Self::execute_standalone_open`] with a worker-signed
    /// `Ed25519SigVerify` precompile instruction.
    pub fn execute(&mut self, ix: &Instruction, signer: &Address) -> Result<(), Dispute58Error> {
        if ix.program_id != self.court_id {
            return Err(Dispute58Error::MalformedData);
        }
        // Measure serialized legacy Solana transaction size and enforce 1,232 B packet MTU.
        let msg = Message::new(&[ix.clone()], Some(signer));
        let tx = Transaction::new_unsigned(msg);
        let tx_len = bincode::serialize(&tx)
            .map_err(|_| Dispute58Error::MalformedData)?
            .len();
        if tx_len > DISPUTE58_LEGACY_TX_MTU {
            return Err(Dispute58Error::MalformedData);
        }

        let (&opcode, args) = ix
            .data
            .split_first()
            .ok_or(Dispute58Error::MalformedData)?;

        match opcode {
            d58_op::OPEN_DISPUTE => {
                // Standalone opens without a preceding worker-signed Ed25519SigVerify instruction
                // MUST fail closed!
                return Err(Dispute58Error::MissingWorkerSignature);
            }
            d58_op::OPEN_BSTAR => {
                self.require_role(ix, signer, off::CHALLENGER)?;
                apply_open_b_star(sha256v, &mut self.state, args, self.slot)?;
            }
            d58_op::WORKER_OPEN_Y => {
                self.require_role(ix, signer, off::WORKER)?;
                apply_worker_open_y(sha256v, &mut self.state, args, self.slot)?;
            }
            d58_op::SELECT_CASE => {
                self.require_role(ix, signer, off::CHALLENGER)?;
                apply_select_case(sha256v, &mut self.state, args, self.slot)?;
            }
            d58_op::WORKER_POST_COARSE => {
                self.require_role(ix, signer, off::WORKER)?;
                apply_worker_post_coarse(&mut self.state, args, self.slot)?;
            }
            d58_op::CHALLENGER_PICK_CHUNK => {
                self.require_role(ix, signer, off::CHALLENGER)?;
                apply_challenger_pick_chunk(&mut self.state, args, self.slot)?;
            }
            d58_op::WORKER_POST_FINE => {
                self.require_role(ix, signer, off::WORKER)?;
                apply_worker_post_fine(&mut self.state, args, self.slot)?;
            }
            d58_op::RESOLVE_CASE_B_STEP => {
                self.require_role(ix, signer, off::CHALLENGER)?;
                apply_resolve_case_b_step(sha256v, &mut self.state, args, self.slot)?;
            }
            d58_op::RESOLVE_CASE_A_STEP => {
                self.require_role(ix, signer, off::CHALLENGER)?;
                apply_resolve_case_a_step(sha256v, &mut self.state, args, self.slot)?;
            }
            d58_op::CLAIM_TIMEOUT => {
                if self.closed_tombstone.is_some()
                    || ix.accounts.len() != 2
                    || self.pda != Some(ix.accounts[0].pubkey)
                    || ix.accounts[1].pubkey != *signer
                    || !ix.accounts[1].is_signer
                    || !args.is_empty()
                {
                    return Err(Dispute58Error::MalformedData);
                }
                apply_claim_timeout(&mut self.state, self.slot)?;
            }
            d58_op::CLOSE_DISPUTE => {
                if self.closed_tombstone.is_some()
                    || !args.is_empty()
                    || ix.accounts.len() < 3
                    || self.pda != Some(ix.accounts[0].pubkey)
                {
                    return Err(Dispute58Error::MalformedData);
                }
                let st = check_state_magic(&self.state)?;
                if !matches!(
                    st,
                    Dispute58Status::SlashWorker | Dispute58Status::ExonerateWorker
                ) {
                    return Err(Dispute58Error::InvalidState);
                }
                if ix.accounts[1].pubkey.as_ref() != &self.state[off::CHALLENGER..off::CHALLENGER + 32]
                    || ix.accounts[2].pubkey.as_ref() != &self.state[off::WORKER..off::WORKER + 32]
                {
                    return Err(Dispute58Error::MalformedData);
                }
                let mut tomb = [0u8; DISPUTE58_TOMBSTONE_LEN];
                tomb[..8].copy_from_slice(&DISPUTE58_CLOSED_MAGIC);
                tomb[8] = st as u8;
                tomb[9] = self.state[off::FAULT_KIND];
                self.closed_tombstone = Some(tomb);
            }
            _ => return Err(Dispute58Error::MalformedData),
        }

        self.max_tx_bytes = self.max_tx_bytes.max(tx_len);
        self.instructions.push(ix.clone());
        Ok(())
    }
}

// -----------------------------------------------------------------------------------------------
// Packed Multi-Row `StreamReinsPIRe` -> Standalone `Dispute58` (`DRGD58OP1`, <= 1,198 B) Bridge
// -----------------------------------------------------------------------------------------------

/// Public `Dispute58` model commitments for one multi-row packed `PackedStreamServerLayer`
/// (`packed_rows = R`, `block_cols`, single shared `KskUpload`): shares the canonical `W` matrix
/// commitment (`N` columns) and holds one `H'_{W, packed, r}` 2-level Merkle tree per packed row
/// slot `r in 0..R` so BOTH Case B (matmul) and Case A (packing) adjudicate any cell `(r, j)`
/// directly on Solana's `Dispute58` court (`m_rows = 1`, `d_m = 0`) with zero framing risk!
#[derive(Clone, Debug)]
pub struct PackedModelCommitments {
    pub dim_k: usize,
    pub dim_n: usize,
    pub packed_rows: usize,
    pub block_cols: usize,
    pub case_a_len: usize,
    pub scale_mode: ScaleMode,
    pub scale_shift_s: i8,
    pub w_mat_tree: MerkleTree58,
    pub w_col_trees: Vec<MerkleTree58>,
    pub w_col_blocks: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
    pub h_mat_trees: Vec<MerkleTree58>,
    pub h_col_trees: Vec<Vec<MerkleTree58>>,
    pub h_col_chunks: Vec<Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>>,
    pub h_cols_per_row: Vec<Vec<Vec<u64>>>,
}

impl PackedModelCommitments {
    /// Build canonical `Dispute58` `(W, H'_{W, packed, 0..R})` commitments from `.ptq1` tile bytes
    /// and all `packed_rows * dim_n` extracted `H'_{W, packed}` rows.
    pub fn from_ptq1_and_packed_h_rows(
        ptq1_tiles: &[u8],
        dim_k: usize,
        dim_n: usize,
        packed_rows: usize,
        block_cols: usize,
        packed_h_rows: Vec<Vec<u64>>,
    ) -> Result<Self, String> {
        if packed_rows == 0 || packed_h_rows.len() != packed_rows.saturating_mul(dim_n) {
            return Err("packed H'_W row count must equal packed_rows * dim_n".into());
        }
        let (w_mat_tree, w_col_trees, w_col_blocks) =
            build_w_mat_tree_from_ptq1_tiles(ptq1_tiles, dim_k, dim_n, true)
                .ok_or_else(|| "failed to build Dispute58 W matrix tree".to_string())?;
        let case_a_len = packed_h_rows[0].len();
        let mut h_mat_trees = Vec::with_capacity(packed_rows);
        let mut h_col_trees = Vec::with_capacity(packed_rows);
        let mut h_col_chunks = Vec::with_capacity(packed_rows);
        let mut h_cols_per_row = Vec::with_capacity(packed_rows);
        let mut iter = packed_h_rows.into_iter();
        for _ in 0..packed_rows {
            let row_h_cols: Vec<Vec<u64>> = iter.by_ref().take(dim_n).collect();
            if row_h_cols.len() != dim_n || row_h_cols.iter().any(|r| r.len() != case_a_len) {
                return Err("irregular packed H'_W row shape".into());
            }
            let (mat_tree, col_trees, col_chunks) = build_h_mat_tree(&row_h_cols)
                .ok_or_else(|| "failed to build packed Dispute58 H'_W matrix tree".to_string())?;
            h_mat_trees.push(mat_tree);
            h_col_trees.push(col_trees);
            h_col_chunks.push(col_chunks);
            h_cols_per_row.push(row_h_cols);
        }
        Ok(Self {
            dim_k,
            dim_n,
            packed_rows,
            block_cols,
            case_a_len,
            scale_mode: ScaleMode::ColMaxNorm7Int,
            scale_shift_s: 0,
            w_mat_tree,
            w_col_trees,
            w_col_blocks,
            h_mat_trees,
            h_col_trees,
            h_col_chunks,
            h_cols_per_row,
        })
    }

    /// Build canonical packed `Dispute58` commitments directly from `.ptq1` tiles and matching `IntWeight`.
    #[allow(clippy::too_many_arguments)]
    pub fn from_ptq1_packed(
        ptq1_tiles: &[u8],
        dim_k: usize,
        dim_n: usize,
        iw: &IntWeight,
        params: &StreamParams,
        crs: &[u8; 32],
        layer_id: u64,
        packed_rows: usize,
        block_cols: usize,
    ) -> Result<Self, String> {
        if iw.k != dim_k || iw.n != dim_n {
            return Err(format!(
                "IntWeight shape {}x{} != expected {dim_k}x{dim_n}",
                iw.k, iw.n
            ));
        }
        let h_rows = extract_packed_h_prime_rows_ntt(
            params,
            crs,
            layer_id,
            iw,
            packed_rows,
            block_cols,
        )
        .map_err(|e| format!("extract_packed_h_prime_rows_ntt: {e:?}"))?;
        Self::from_ptq1_and_packed_h_rows(
            ptq1_tiles,
            dim_k,
            dim_n,
            packed_rows,
            block_cols,
            h_rows,
        )
    }

    /// Build canonical packed `Dispute58` commitments directly from raw Bonsai `PTQ1_0` GGUF blocks.
    #[allow(clippy::too_many_arguments)]
    pub fn from_bonsai_ptq1_packed(
        raw_gguf_blocks: &[u8],
        dim_k: usize,
        dim_n: usize,
        iw: &IntWeight,
        params: &StreamParams,
        crs: &[u8; 32],
        layer_id: u64,
        packed_rows: usize,
        block_cols: usize,
    ) -> Result<Self, String> {
        let (ptq1_tiles, _stats) =
            crate::gguf_import::transcode_tensor(raw_gguf_blocks, dim_k, dim_n)
                .map_err(|e| format!("transcode_tensor for packed Dispute58: {e}"))?;
        Self::from_ptq1_packed(
            &ptq1_tiles,
            dim_k,
            dim_n,
            iw,
            params,
            crs,
            layer_id,
            packed_rows,
            block_cols,
        )
    }

    #[inline]
    pub fn w_mat_root(&self) -> [u8; 32] {
        self.w_mat_tree.root()
    }

    #[inline]
    pub fn h_mat_root_for_row(&self, row_slot: usize) -> Option<[u8; 32]> {
        self.h_mat_trees.get(row_slot).map(MerkleTree58::root)
    }

    pub fn h_mat_roots(&self) -> Vec<[u8; 32]> {
        self.h_mat_trees.iter().map(MerkleTree58::root).collect()
    }

    /// Project this packed model commitment onto row slot `row_slot < packed_rows` as a standard
    /// [`StreamModelCommitments`] (`dim_k x dim_n` with `H'_{W, packed, row_slot}`).
    pub fn row_model_commitments(&self, row_slot: usize) -> Option<StreamModelCommitments> {
        if row_slot >= self.packed_rows {
            return None;
        }
        Some(StreamModelCommitments {
            dim_k: self.dim_k,
            dim_n: self.dim_n,
            case_a_len: self.case_a_len,
            scale_mode: self.scale_mode,
            scale_shift_s: self.scale_shift_s,
            w_mat_tree: self.w_mat_tree.clone(),
            w_col_trees: self.w_col_trees.clone(),
            w_col_blocks: self.w_col_blocks.clone(),
            h_mat_tree: self.h_mat_trees[row_slot].clone(),
            h_col_trees: self.h_col_trees[row_slot].clone(),
            h_col_chunks: self.h_col_chunks[row_slot].clone(),
            h_cols: self.h_cols_per_row[row_slot].clone(),
        })
    }
}

/// Build canonical `DRGD58OP1` `open_statement_body` (`274 B`) and `41 B` signing message for one
/// row slot (`m_rows = 1`) of a packed multi-row `PackedStreamResponse`.
#[allow(clippy::too_many_arguments)]
pub fn packed_row_open_statement(
    court_id: &Address,
    scale_mode: ScaleMode,
    scale_shift_s: i8,
    receipt_digest: &[u8; 32],
    worker_ed25519: &[u8; 32],
    w_matrix_root: &[u8; 32],
    h_matrix_root_row: &[u8; 32],
    query_root_row: &[u8; 32],
    ksk_root_single: &[u8; 32],
    y_root_row: &[u8; 32],
    b_star_root_row: &[u8; 32],
    dim_k: u32,
    dim_n: u32,
    case_a_len: u32,
) -> ([u8; OPEN_STMT_BODY_LEN], [u8; OPEN_STMT_MSG_LEN]) {
    let body = open_statement_body(
        scale_mode,
        scale_shift_s,
        receipt_digest,
        worker_ed25519,
        w_matrix_root,
        h_matrix_root_row,
        query_root_row,
        ksk_root_single,
        y_root_row,
        b_star_root_row,
        1, // single-row slot projection
        dim_k,
        dim_n,
        case_a_len,
    );
    let msg = open_statement_message(sha256v, court_id.as_array(), &body);
    (body, msg)
}

/// The defense of a packed batch receipt itself (`m_rows = packed_rows`, `Y` root over all
/// `packed_rows * n` cells): the query, `Y` and `b*` trees of a packed answer are the ones a plain
/// `packed_rows`-row answer has, and every row runs under the one staged KSK. `y_tree` must be
/// the tree of `y_row_major`.
pub fn packed_batch_defense(
    query: &PackedStreamBatchQuery,
    upload_ksk: &KskUpload,
    n_cols: usize,
    y_row_major: Vec<u64>,
    y_tree: MerkleTree58,
) -> Result<StreamWorkerDefense, String> {
    let rows = query.packed_rows;
    if rows == 0
        || query.b_packed.len() != rows.saturating_mul(query.k)
        || y_row_major.len() != rows.saturating_mul(n_cols)
    {
        return Err("packed batch defense shape mismatch".into());
    }
    let ksk_flat = upload_ksk.flatten_gadget_major();
    Ok(StreamWorkerDefense {
        m_rows: rows,
        dim_k: query.k,
        dim_n: n_cols,
        query_b: query.b_packed.clone(),
        ksk_rows: vec![ksk_flat; rows],
        y_row_major,
        y_tree,
    })
}

/// Worker-side helper: compute canonical per-row `Dispute58` `y_root`s, per-row `DRGD58OP1`
/// Ed25519 open signatures, and per-row [`StreamWorkerDefense`] bundles for a packed multi-row
/// response `(query, upload_ksk, resp, y_row_major)`. The open statements name
/// `worker_ed25519_pk`; `sign_row_opens(court_id, bodies)` returns one signature per body (see
/// [`crate::worker_signer::WorkerSigner::sign_packed_row_opens`]).
#[allow(clippy::too_many_arguments)]
pub fn produce_packed_row_d58_sigs_and_defenses(
    court_id: &Address,
    scale_mode: ScaleMode,
    scale_shift_s: i8,
    receipt_digest: &[u8; 32],
    w_matrix_root: &[u8; 32],
    h_matrix_roots_per_row: &[[u8; 32]],
    case_a_len: u32,
    query: &PackedStreamBatchQuery,
    upload_ksk: &KskUpload,
    resp: &PackedStreamResponse,
    y_row_major: &[u64],
    worker_ed25519_pk: &[u8; 32],
    sign_row_opens: impl FnOnce(&Address, &[[u8; OPEN_STMT_BODY_LEN]]) -> Result<Vec<[u8; 64]>, String>,
) -> Result<(Vec<[u8; 32]>, Vec<[u8; 64]>, Vec<StreamWorkerDefense>), String> {
    let r_count = query.packed_rows;
    if r_count == 0
        || resp.packed_rows != r_count
        || h_matrix_roots_per_row.len() != r_count
        || y_row_major.len() != r_count.saturating_mul(resp.n_cols)
    {
        return Err("packed Dispute58 receipt shape mismatch".into());
    }
    let ksk_single = std::slice::from_ref(upload_ksk);
    let ksk_root = ksk_upload_dispute58_root(ksk_single)
        .ok_or_else(|| "non-canonical packed KSK residues".to_string())?;
    let ksk_flat = upload_ksk.flatten_gadget_major();

    let mut per_row_y_roots = Vec::with_capacity(r_count);
    let mut bodies = Vec::with_capacity(r_count);
    let mut defenses = Vec::with_capacity(r_count);
    for r in 0..r_count {
        let q_row_root = query
            .dispute58_row_query_root(r)
            .ok_or_else(|| format!("failed to build packed row {r} query_root"))?;
        let b_row_root = resp
            .dispute58_row_b_star_root(r)
            .ok_or_else(|| format!("failed to build packed row {r} b_star_root"))?;
        let y_slice = &y_row_major[r * resp.n_cols..(r + 1) * resp.n_cols];
        let y_tree = build_y58_tree(y_slice)
            .ok_or_else(|| format!("non-canonical packed row {r} Y residues"))?;
        let y_row_root = y_tree.root();
        let (body, _msg) = packed_row_open_statement(
            court_id,
            scale_mode,
            scale_shift_s,
            receipt_digest,
            worker_ed25519_pk,
            w_matrix_root,
            &h_matrix_roots_per_row[r],
            &q_row_root,
            &ksk_root,
            &y_row_root,
            &b_row_root,
            query.k as u32,
            resp.n_cols as u32,
            case_a_len,
        );
        per_row_y_roots.push(y_row_root);
        bodies.push(body);
        defenses.push(StreamWorkerDefense {
            m_rows: 1,
            dim_k: query.k,
            dim_n: resp.n_cols,
            query_b: query.b_packed[r * query.k..(r + 1) * query.k].to_vec(),
            ksk_rows: vec![ksk_flat.clone()],
            y_row_major: y_slice.to_vec(),
            y_tree,
        });
    }
    let per_row_sigs = sign_row_opens(court_id, &bodies)?;
    if per_row_sigs.len() != r_count {
        return Err("row-open signer returned the wrong number of signatures".into());
    }
    Ok((per_row_y_roots, per_row_sigs, defenses))
}

/// Complete, self-verifying **standalone `Dispute58` (`DRGD58OP1`, `<= 1,198 B`)** court-open
/// transaction localized to a single corrupted entry `(row_slot, col_j)` inside a packed
/// multi-row `PackedStreamResponse`.
///
/// A standalone case (`OP_OPEN_DISPUTE`, no source program) settles only its own escrow: the
/// worker's staked bond is not touched by its verdict. The bond is slashed for a wrong column
/// only through `OPEN_BOND_DISPUTE` (which opens the court case by CPI and slashes on
/// `SETTLE_BOND_SLASH`) or `INSTANT_SCAN_COLUMN_SLASH`, both of which start from the signed receipt.
#[derive(Clone, Debug)]
pub struct StandaloneDispute58Proof {
    pub row_slot: usize,
    pub col_j: usize,
    pub court_id: Address,
    pub challenger: Address,
    pub pda: Address,
    pub open_args: D58OpenDisputeArgs,
    pub worker_open_sig: [u8; 64],
    pub ed25519_ix: Instruction,
    pub open_ix: Instruction,
    /// Exact serialized legacy Solana transaction size (`[ed25519_ix, open_ix]`), strictly `<= 1,198 B`.
    pub legacy_tx_bytes: usize,
}

impl StandaloneDispute58Proof {
    /// Strictly verify this standalone `DRGD58OP1` proof against the `1,198 B` budget,
    /// `Ed25519SigVerify` precompile extraction, `verify_b_star_opening`, canonical standalone PDA,
    /// and a live [`Dispute58CourtProcessor::execute_standalone_open`] check!
    pub fn verify(&self, start_slot: u64) -> Result<(), String> {
        if self.legacy_tx_bytes > DISPUTE58_STANDALONE_PROOF_MAX_BYTES {
            return Err(format!(
                "standalone DRGD58OP1 proof {} B exceeds {} B budget",
                self.legacy_tx_bytes, DISPUTE58_STANDALONE_PROOF_MAX_BYTES
            ));
        }
        let (expected_pda, _) = d58_standalone_pda(&self.court_id, &self.open_args);
        if self.pda != expected_pda {
            return Err("standalone Dispute58 PDA mismatch".into());
        }
        let expected_msg = d58_open_statement_message(&self.court_id, &self.open_args);
        let sig_bytes = extract_open_ed25519_sig(
            &self.ed25519_ix.data,
            self.open_args.worker.as_array(),
            &expected_msg,
            1,
            |b| ed25519_y_is_canonical(b) && *b != [0u8; 32],
        )
        .ok_or_else(|| "Ed25519SigVerify precompile check failed on DRGD58OP1".to_string())?;
        if sig_bytes != &self.worker_open_sig {
            return Err("worker_open_sig mismatch against Ed25519SigVerify ix".into());
        }
        let vk = VerifyingKey::from_bytes(self.open_args.worker.as_array())
            .map_err(|_| "invalid worker Ed25519 pubkey".to_string())?;
        vk.verify_strict(&expected_msg, &Signature::from_bytes(sig_bytes))
            .map_err(|_| "strict Ed25519 verification of DRGD58OP1 failed".to_string())?;
        verify_b_star_opening(
            sha256v,
            &self.open_args.b_star_root,
            self.open_args.m_rows,
            self.open_args.dim_n,
            self.open_args.row_t,
            self.open_args.col_j,
            self.open_args.b_star_val,
            &self.open_args.b_star_path,
        )
        .map_err(|e| format!("verify_b_star_opening failed: {e:?}"))?;
        let mut proc = Dispute58CourtProcessor::new(self.court_id, start_slot);
        proc.execute_standalone_open(&self.ed25519_ix, &self.open_ix, &self.challenger)
            .map_err(|e| format!("Dispute58CourtProcessor::execute_standalone_open failed: {e:?}"))?;
        Ok(())
    }

    /// The `DRGD58P1` encoding of this proof, used as the fault evidence after the signed receipt
    /// in an off-chain [`AttestedFraudProof::for_column`] bundle. No on-chain instruction parses
    /// it: `OPEN_ED448_FRAUD_SLASH` carries no `aux_evidence`, and the court takes `open_ix` itself.
    pub fn to_aux_evidence_bytes(&self) -> Vec<u8> {
        let mut out = Vec::with_capacity(
            8 + 4 + 4 + 4 + self.ed25519_ix.data.len() + 4 + self.open_ix.data.len(),
        );
        out.extend_from_slice(b"DRGD58P1");
        out.extend_from_slice(&(self.row_slot as u32).to_le_bytes());
        out.extend_from_slice(&(self.col_j as u32).to_le_bytes());
        out.extend_from_slice(&(self.ed25519_ix.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.ed25519_ix.data);
        out.extend_from_slice(&(self.open_ix.data.len() as u32).to_le_bytes());
        out.extend_from_slice(&self.open_ix.data);
        out
    }
}

/// Off-chain Ed448 attribution of a disputed packed multi-row worker receipt: the worker's
/// `CorruptStreamColumn` commitment verifies under the same chunked cursor the on-chain Ed448 job
/// runs. `fraud_digest` is `computational_fraud_digest` of that statement; the program keys no job
/// on it, because a single `CorruptStreamColumn` statement is not slashable on chain (only a pair,
/// as an equivocation).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PackedEd448SlashVerification {
    pub operator_id: OperatorId,
    pub fraud_digest: [u8; 32],
    pub cursor_steps: usize,
    pub envelope_receipt_digest: [u8; 32],
}

/// Verify a worker's Ed448 `WorkerStreamReceipt` + `WorkerEd448Signer` commitment and its
/// `DRGMLJF1` attestation against [`AttestedFraudProof`], then run the exact chunked
/// [`dregg_id::ed448::Ed448VerifyCursor`] stepped in [`DEFAULT_STEP_UNITS`] units, as
/// `STEP_ED448_FRAUD_SLASH` would. This attributes the receipt to the worker's staked identity;
/// it is not an on-chain slash, which for a wrong column goes through the receipt (see
/// [`StandaloneDispute58Proof`]).
pub fn verify_packed_ed448_slash_attribution(
    receipt: &crate::worker_ed448::WorkerStreamReceipt,
    commitment_sig: [u8; ED448_SIGNATURE_LEN],
    commitment_pq: PqAttestation,
    epoch: u64,
    pq_root: [u8; 32],
    aux_proof_bytes: &[u8],
    expected_worker_ed448_pk: Ed448VerifyingKey,
) -> Result<PackedEd448SlashVerification, String> {
    if receipt.worker != expected_worker_ed448_pk {
        return Err("WorkerStreamReceipt Ed448 key does not match expected worker".into());
    }
    let proof = AttestedFraudProof::for_column(
        receipt,
        epoch,
        pq_root,
        Ed448Signature(commitment_sig),
        commitment_pq,
        aux_proof_bytes,
    );
    proof
        .verify()
        .map_err(|e| format!("attested fraud proof verification failed: {e}"))?;
    let env = &proof.envelope;
    let fraud_digest = computational_fraud_digest(host_sha256, &env.stmt_a);

    // Run the exact chunked `Ed448VerifyCursor` driven by on-chain `STEP_ED448_FRAUD_SLASH`.
    let mut cursor_buf = [0u8; ED448_VERIFY_CURSOR_LEN];
    let mut cur = begin_statement_cursor(
        &mut cursor_buf,
        &receipt.worker,
        &env.stmt_a,
        &Ed448Signature(commitment_sig),
    )
    .map_err(|e| format!("ed448_slash begin_statement_cursor failed: {e:?}"))?;
    let mut cursor_steps = 0usize;
    loop {
        cursor_steps += 1;
        match cur.step(u32::from(DEFAULT_STEP_UNITS)) {
            Ed448VerifyStatus::Pending { .. } => continue,
            Ed448VerifyStatus::Accepted => break,
            Ed448VerifyStatus::Rejected(e) => {
                return Err(format!("ed448_slash cursor rejected commitment sig: {e:?}"));
            }
        }
    }
    Ok(PackedEd448SlashVerification {
        operator_id: env.stmt_a.accused_operator,
        fraud_digest,
        cursor_steps,
        envelope_receipt_digest: receipt.digest(),
    })
}

/// Complete captured evidence bundle from a packed multi-row `OP_QUERY_PACKED_COMPACT` execution
/// (`PackedDirectStreamSketch` rejection at `sk_reads == 0`, or optional honest audit capture).
#[derive(Clone)]
pub struct PendingPackedDispute58Evidence {
    pub weight_name: String,
    pub layer_id: u64,
    pub model_id: u64,
    pub matrix_idx: u32,
    pub query_index: usize,
    pub sk_reads_at_capture: u64,
    pub reject_reason: Option<StreamReject>,
    pub court_id: Address,
    pub worker_ed25519: [u8; 32],
    pub qauth: crate::worker_ed448::WorkerQueryAuth,
    pub worker_receipt: crate::worker_ed448::WorkerStreamReceipt,
    pub ed448_commitment_sig: [u8; ED448_SIGNATURE_LEN],
    /// `DRGMLJF1` attestation of the same statement, under `worker_receipt.pq.pk`.
    pub ed448_commitment_pq: PqAttestation,
    pub ed448_epoch: u64,
    pub ed448_pq_root: [u8; 32],
    pub query: PackedStreamBatchQuery,
    pub upload_ksk: KskUpload,
    pub response: PackedStreamResponse,
    pub per_row_y_roots: Vec<[u8; 32]>,
    pub per_row_d58_open_sigs: Vec<[u8; 64]>,
    /// Optional per-row worker defenses (populated when testing interactive worker adjudication;
    /// `None` triggers `WorkerTimeoutY` slashing).
    pub per_row_worker_defense: Option<Vec<StreamWorkerDefense>>,
}

impl std::fmt::Debug for PendingPackedDispute58Evidence {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("PendingPackedDispute58Evidence")
            .field("weight_name", &self.weight_name)
            .field("layer_id", &self.layer_id)
            .field("model_id", &self.model_id)
            .field("matrix_idx", &self.matrix_idx)
            .field("query_index", &self.query_index)
            .field("packed_rows", &self.query.packed_rows)
            .field("dim_k", &self.query.k)
            .field("dim_n", &self.response.n_cols)
            .field("sk_reads_at_capture", &self.sk_reads_at_capture)
            .field("reject_reason", &self.reject_reason)
            .field("seq", &self.qauth.seq)
            .finish()
    }
}

impl PendingPackedDispute58Evidence {
    /// The retained `(FraudProofEnvelope, PqAttestation)` pair for a computational column fault.
    pub fn attested_fraud_proof(&self, fault_evidence: &[u8]) -> AttestedFraudProof {
        AttestedFraudProof::for_column(
            &self.worker_receipt,
            self.ed448_epoch,
            self.ed448_pq_root,
            Ed448Signature(self.ed448_commitment_sig),
            self.ed448_commitment_pq,
            fault_evidence,
        )
    }

    /// Combine two conflicting commitments to one `(channel, seq)` into the envelope and two
    /// `DRGMLJF1` attestations required by `OPEN_ED448_FRAUD_SLASH`.
    pub fn attested_equivocation_with(
        &self,
        other: &Self,
    ) -> Result<AttestedFraudProof, String> {
        let proof = AttestedFraudProof::for_equivocation(
            self.ed448_epoch,
            self.ed448_pq_root,
            (
                &self.worker_receipt,
                Ed448Signature(self.ed448_commitment_sig),
                self.ed448_commitment_pq,
            ),
            (
                &other.worker_receipt,
                Ed448Signature(other.ed448_commitment_sig),
                other.ed448_commitment_pq,
            ),
        );
        proof.verify().map_err(|e| format!("invalid packed equivocation evidence: {e}"))?;
        Ok(proof)
    }

    /// Strict admissibility verification across BOTH the off-chain Ed448 `WorkerStreamReceipt` +
    /// commitment AND all `packed_rows` per-row `DRGD58OP1` Ed25519 open signatures against
    /// trusted public [`PackedModelCommitments`].
    pub fn verify_admissibility(
        &self,
        model: &PackedModelCommitments,
        expected: &Ed448StreamReceiptExpectation,
        expected_worker_ed25519: &[u8; 32],
        observed_slot: u64,
        max_skew: u64,
    ) -> Result<(), String> {
        let r = &self.worker_receipt;
        if self.model_id != expected.model_id
            || self.matrix_idx != expected.matrix_idx
            || &self.worker_ed25519 != expected_worker_ed25519
            || (r.worker, r.model_id, r.matrix_idx, r.m_rows)
                != (expected.worker, expected.model_id, expected.matrix_idx, expected.m_rows)
        {
            return Err("packed worker/model_id/matrix_idx/m_rows mismatch against independent expectation".into());
        }
        let r_count = self.query.packed_rows;
        if r_count == 0
            || r_count != model.packed_rows
            || self.query.k != model.dim_k
            || self.response.packed_rows != r_count
            || self.response.n_cols != model.dim_n
            || self.per_row_y_roots.len() != r_count
            || self.per_row_d58_open_sigs.len() != r_count
        {
            return Err("packed evidence dimensions mismatch against PackedModelCommitments".into());
        }
        let batch_b_root = self
            .response
            .dispute58_b_star_root()
            .ok_or_else(|| "non-canonical packed b*".to_string())?;
        self.worker_receipt
            .verify_against_client_auth(&self.qauth, &batch_b_root, observed_slot, max_skew)
            .map_err(|e| format!("WorkerStreamReceipt verify failed: {e}"))?;
        self.attested_fraud_proof(&[])
            .verify()
            .map_err(|e| format!("WorkerEd448 commitment/PQ attestation verify failed: {e}"))?;
        let batch_q_root = self
            .query
            .dispute58_query_root()
            .ok_or_else(|| "non-canonical packed query".to_string())?;
        if batch_q_root != self.qauth.query_root {
            return Err("packed query_root mismatch against signed Ed448 QAUTH".into());
        }
        let ksk_single = std::slice::from_ref(&self.upload_ksk);
        let ksk_root = ksk_upload_dispute58_root(ksk_single)
            .ok_or_else(|| "non-canonical packed KSK".to_string())?;
        if ksk_root != self.qauth.ksk_root {
            return Err("packed ksk_root mismatch against signed Ed448 QAUTH".into());
        }
        if self.worker_receipt.m_rows as usize != r_count {
            return Err("WorkerStreamReceipt m_rows != packed_rows".into());
        }
        let worker_vk = VerifyingKey::from_bytes(expected_worker_ed25519)
            .map_err(|_| "invalid worker Ed25519 verifying key".to_string())?;
        let receipt_digest = self.worker_receipt.digest();
        let w_mat_root = model.w_mat_root();
        for r in 0..r_count {
            let y_row_root = self.per_row_y_roots[r];
            let b_row_root = self
                .response
                .dispute58_row_b_star_root(r)
                .ok_or_else(|| format!("non-canonical row {r} b*"))?;
            if y_row_root == [0u8; 32] || y_row_root == b_row_root {
                return Err(format!("degenerate row {r} y_root / b_star_root"));
            }
            let q_row_root = self
                .query
                .dispute58_row_query_root(r)
                .ok_or_else(|| format!("non-canonical row {r} query"))?;
            let h_row_root = model
                .h_mat_root_for_row(r)
                .ok_or_else(|| format!("missing h_mat_root for row {r}"))?;
            let (_body, msg) = packed_row_open_statement(
                &self.court_id,
                model.scale_mode,
                model.scale_shift_s,
                &receipt_digest,
                expected_worker_ed25519,
                &w_mat_root,
                &h_row_root,
                &q_row_root,
                &ksk_root,
                &y_row_root,
                &b_row_root,
                model.dim_k as u32,
                model.dim_n as u32,
                model.case_a_len as u32,
            );
            worker_vk
                .verify_strict(&msg, &Signature::from_bytes(&self.per_row_d58_open_sigs[r]))
                .map_err(|_| format!("invalid DRGD58OP1 Ed25519 open signature on packed row {r}"))?;
        }
        Ok(())
    }

    pub fn challenger<'a>(
        &self,
        model: &'a PackedModelCommitments,
    ) -> Result<PackedStreamDisputeChallenger<'a>, String> {
        PackedStreamDisputeChallenger::new(model, &self.query, &self.upload_ksk, &self.response)
    }
}

/// Complete outcome of a standalone packed multi-row `Dispute58` adjudication with off-chain
/// Ed448 attribution.
#[derive(Clone, Debug)]
pub struct PackedDispute58Outcome {
    pub row_slot: usize,
    pub col_j: usize,
    pub standalone_proof: StandaloneDispute58Proof,
    pub ed448_verification: PackedEd448SlashVerification,
    pub court_outcome: Dispute58CourtOutcome,
}

/// Watcher/challenger driver for a disputed packed multi-row [`PackedStreamResponse`]:
/// pinpoints any corrupted entry `(row_slot, col_j)` across all `packed_rows * dim_n` outputs,
/// builds a valid standalone `Dispute58` (`DRGD58OP1`, `<= 1,198 B`) proof for row slot `row_slot`,
/// checks the worker's Ed448 attribution off chain, and drives the full 2-round
/// `(Coarse, Fine)` standalone `Dispute58` court.
pub struct PackedStreamDisputeChallenger<'a> {
    pub model: &'a PackedModelCommitments,
    pub query: PackedStreamBatchQuery,
    pub upload_ksk: KskUpload,
    pub ksk_flat: Vec<u64>,
    pub ksk_top_tree: MerkleTree58,
    pub response: PackedStreamResponse,
    pub b_star_row_trees: Vec<MerkleTree58>,
}

impl<'a> PackedStreamDisputeChallenger<'a> {
    pub fn new(
        model: &'a PackedModelCommitments,
        query: &PackedStreamBatchQuery,
        upload_ksk: &KskUpload,
        response: &PackedStreamResponse,
    ) -> Result<Self, String> {
        if query.packed_rows != model.packed_rows
            || query.k != model.dim_k
            || response.packed_rows != model.packed_rows
            || response.n_cols != model.dim_n
        {
            return Err("packed challenger dimensions mismatch".into());
        }
        let ksk_single = std::slice::from_ref(upload_ksk);
        let (ksk_top_tree, _, _) = ksk_upload_dispute58_tree(ksk_single)
            .ok_or_else(|| "failed to build packed KSK tree".to_string())?;
        let mut b_star_row_trees = Vec::with_capacity(model.packed_rows);
        for r in 0..model.packed_rows {
            let tree = response
                .dispute58_row_b_star_tree(r)
                .ok_or_else(|| format!("failed to build packed row {r} b* tree"))?;
            b_star_row_trees.push(tree);
        }
        Ok(Self {
            model,
            query: query.clone(),
            upload_ksk: upload_ksk.clone(),
            ksk_flat: upload_ksk.flatten_gadget_major(),
            ksk_top_tree,
            response: response.clone(),
            b_star_row_trees,
        })
    }

    pub fn honest_y_cell(&self, row_slot: usize, col_j: usize) -> Option<u64> {
        let dots = eval_case_b_column_dots(
            &self.query.b_packed,
            self.model.dim_k,
            row_slot,
            self.model.w_col_blocks.get(col_j)?,
            self.model.scale_mode,
            self.model.scale_shift_s,
        )?;
        complete_dot_total(&dots)
    }

    pub fn honest_packing_cell(&self, row_slot: usize, col_j: usize) -> Option<u64> {
        let h_row = self.model.h_cols_per_row.get(row_slot)?.get(col_j)?;
        let dots = eval_case_a_column_dots(h_row, &self.ksk_flat)?;
        complete_dot_total(&dots)
    }

    /// Pinpoint the first column `col_j` in packed row slot `row_slot` whose `b*` disagrees with
    /// honest `Y[row_slot, col_j] + <h_packed[row_slot, col_j], ksk_b>`.
    pub fn locate_bad_col(&self, row_slot: usize) -> Option<usize> {
        for col_j in 0..self.model.dim_n {
            let y_h = self.honest_y_cell(row_slot, col_j)?;
            let p_h = self.honest_packing_cell(row_slot, col_j)?;
            let expected_b_star = addq58(y_h, p_h);
            if self.response.b_star[row_slot * self.model.dim_n + col_j] != expected_b_star {
                return Some(col_j);
            }
        }
        None
    }

    /// Scan all `0..packed_rows` and return the first `(row_slot, col_j)` whose `b*` disagrees
    /// with the exact honest packed evaluation!
    pub fn locate_bad_cell(&self) -> Option<(usize, usize)> {
        for row_slot in 0..self.model.packed_rows {
            if let Some(col_j) = self.locate_bad_col(row_slot) {
                return Some((row_slot, col_j));
            }
        }
        None
    }

    /// Generate a verified **standalone `Dispute58` (`DRGD58OP1`, `<= 1,198 B`)** court-open
    /// transaction for `(row_slot, col_j)` (auto-localized if `explicit_cell` is `None`).
    pub fn build_standalone_dispute58_proof(
        &self,
        evidence: &PendingPackedDispute58Evidence,
        challenger: Address,
        start_slot: u64,
        explicit_cell: Option<(usize, usize)>,
    ) -> Result<StandaloneDispute58Proof, String> {
        let (row_slot, col_j) = match explicit_cell {
            Some(c) => c,
            None => self
                .locate_bad_cell()
                .ok_or_else(|| "no disagreeing (row_slot, col) found in PackedStreamResponse".to_string())?,
        };
        if row_slot >= self.model.packed_rows || col_j >= self.model.dim_n {
            return Err(format!(
                "disputed packed cell ({row_slot}, {col_j}) out of bounds for {}x{}",
                self.model.packed_rows, self.model.dim_n
            ));
        }
        let q_row_root = self
            .query
            .dispute58_row_query_root(row_slot)
            .ok_or_else(|| "failed to build row query_root".to_string())?;
        let b_row_tree = &self.b_star_row_trees[row_slot];
        let b_val = self.response.b_star[row_slot * self.model.dim_n + col_j];
        let b_path = b_row_tree.prove_bytes(col_j);
        let worker_addr = Address::new_from_array(evidence.worker_ed25519);
        let open_args = D58OpenDisputeArgs {
            scale_mode: self.model.scale_mode,
            scale_shift_s: self.model.scale_shift_s,
            receipt_digest: evidence.worker_receipt.digest(),
            worker: worker_addr,
            w_matrix_root: self.model.w_mat_root(),
            h_matrix_root: self
                .model
                .h_mat_root_for_row(row_slot)
                .ok_or_else(|| "missing packed h_mat_root".to_string())?,
            query_root: q_row_root,
            ksk_root: self.ksk_top_tree.root(),
            y_root: *evidence
                .per_row_y_roots
                .get(row_slot)
                .ok_or_else(|| "missing per_row_y_root".to_string())?,
            b_star_root: b_row_tree.root(),
            m_rows: 1,
            dim_k: self.model.dim_k as u32,
            dim_n: self.model.dim_n as u32,
            case_a_len: self.model.case_a_len as u32,
            row_t: 0,
            col_j: col_j as u32,
            b_star_val: b_val,
            b_star_path: b_path,
        };
        let worker_open_sig = *evidence
            .per_row_d58_open_sigs
            .get(row_slot)
            .ok_or_else(|| "missing per_row_d58_open_sig".to_string())?;
        let (pda, _) = d58_standalone_pda(&evidence.court_id, &open_args);
        let ed25519_ix =
            ix_d58_open_statement_sig(&evidence.court_id, &open_args, &worker_open_sig, 1);
        let open_ix = ix_d58_open_dispute(&evidence.court_id, &challenger, &open_args);
        let msg = Message::new(&[ed25519_ix.clone(), open_ix.clone()], Some(&challenger));
        let legacy_tx_bytes = bincode::serialize(&Transaction::new_unsigned(msg))
            .map_err(|e| format!("bincode serialize standalone DRGD58OP1 tx: {e}"))?
            .len();
        let proof = StandaloneDispute58Proof {
            row_slot,
            col_j,
            court_id: evidence.court_id,
            challenger,
            pda,
            open_args,
            worker_open_sig,
            ed25519_ix,
            open_ix,
            legacy_tx_bytes,
        };
        proof.verify(start_slot)?;
        Ok(proof)
    }

    /// Drive a captured [`PendingPackedDispute58Evidence`] bundle end-to-end:
    /// 1. Verify full packed receipt + `QAUTH` + all `R` `DRGD58OP1` open signatures;
    /// 2. Pinpoint `(row_slot, col_j)` and build a verified standalone `Dispute58` (`DRGD58OP1`,
    ///    `<= 1,198 B`) proof;
    /// 3. Check the worker's Ed448 attribution off chain via `verify_stream_column_envelope` and
    ///    the chunked `Ed448VerifyCursor` (no on-chain instruction takes this single statement);
    /// 4. Adjudicate the full standalone 2-round `(Coarse, Fine)` `Dispute58` court (`CaseBMatmul`,
    ///    `CaseAPacking`, timeout slashing, OR honest worker exoneration) through `DRGD58CL` close!
    #[allow(clippy::too_many_arguments)]
    pub fn drive_standalone_dispute58(
        &self,
        evidence: &PendingPackedDispute58Evidence,
        expected: &Ed448StreamReceiptExpectation,
        expected_worker_ed25519: &[u8; 32],
        challenger: Address,
        start_slot: u64,
        observed_slot: u64,
        max_slot_skew: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
        force_case: Option<CaseKind>,
    ) -> Result<PackedDispute58Outcome, String> {
        evidence.verify_admissibility(
            self.model,
            expected,
            expected_worker_ed25519,
            observed_slot,
            max_slot_skew,
        )?;
        let standalone_proof =
            self.build_standalone_dispute58_proof(evidence, challenger, start_slot, explicit_cell)?;
        let row_slot = standalone_proof.row_slot;
        let col_j = standalone_proof.col_j;

        let aux_bytes = standalone_proof.to_aux_evidence_bytes();
        let ed448_verification = verify_packed_ed448_slash_attribution(
            &evidence.worker_receipt,
            evidence.ed448_commitment_sig,
            evidence.ed448_commitment_pq,
            evidence.ed448_epoch,
            evidence.ed448_pq_root,
            &aux_bytes,
            expected.worker,
        )?;

        // Project to row slot `row_slot` (`m_rows = 1`) for the exact 2-round Dispute58 court!
        let row_model = self
            .model
            .row_model_commitments(row_slot)
            .ok_or_else(|| "row_model_commitments out of range".to_string())?;
        let row_query = StreamQuery {
            layer: self.query.layer,
            rows: 1,
            k: self.query.k,
            b: self.query.b_packed[row_slot * self.query.k..(row_slot + 1) * self.query.k].to_vec(),
        };
        let row_resp = StreamResponse {
            rows: 1,
            n_cols: self.response.n_cols,
            b_star: self.response.b_star
                [row_slot * self.response.n_cols..(row_slot + 1) * self.response.n_cols]
                .to_vec(),
            y_root: evidence.per_row_y_roots[row_slot],
        };
        let ksk_single = std::slice::from_ref(&self.upload_ksk);
        let row_chal = StreamDisputeChallenger::new(&row_model, &row_query, ksk_single, &row_resp)?;
        let row_defense = evidence
            .per_row_worker_defense
            .as_ref()
            .and_then(|v| v.get(row_slot));

        let court_id = evidence.court_id;
        let worker_addr = Address::new_from_array(evidence.worker_ed25519);
        let pda = standalone_proof.pda;
        let mut proc = Dispute58CourtProcessor::new(court_id, start_slot);
        proc.execute_standalone_open(&standalone_proof.ed25519_ix, &standalone_proof.open_ix, &challenger)
            .map_err(|e| format!("standalone OPEN_DISPUTE failed: {e:?}"))?;

        let finalize = |proc: &mut Dispute58CourtProcessor,
                        case_kind: CaseKind,
                        picked_chunk: Option<usize>,
                        resolved_step_local: Option<usize>,
                        resolved_step_global: Option<usize>|
         -> Result<Dispute58CourtOutcome, String> {
            let status = proc
                .status()
                .ok_or_else(|| "invalid Dispute58 status after standalone adjudication".to_string())?;
            let fault_kind = proc.fault_kind().unwrap_or(FaultKind::None);
            let verdict = match status {
                Dispute58Status::SlashWorker => Verdict::SlashWorker,
                Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
                other => {
                    return Err(format!("Dispute58 did not reach terminal verdict: {other:?}"));
                }
            };
            let state_snapshot = proc.state().to_vec();
            let close_ix = ix_d58_close_dispute(&court_id, &pda, &challenger, &worker_addr, None);
            proc.execute(&close_ix, &challenger)
                .map_err(|e| format!("CLOSE_DISPUTE failed: {e:?}"))?;
            let tombstone = proc
                .closed_tombstone()
                .ok_or_else(|| "missing DRGD58CL tombstone after CLOSE_DISPUTE".to_string())?;
            Ok(Dispute58CourtOutcome {
                verdict,
                status,
                fault_kind,
                case_kind,
                row_t: 0,
                col_j,
                picked_chunk,
                resolved_step_local,
                resolved_step_global,
                tx_count: proc.instructions_executed().len(),
                max_tx_bytes: proc.max_tx_bytes(),
                onchain_state: state_snapshot,
                tombstone,
                instructions: proc.instructions_executed().to_vec(),
            })
        };

        let court_outcome = if matches!(strategy, WorkerCourtStrategy::WithholdY) || row_defense.is_none() {
            proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
            let to_ix = ix_d58_claim_timeout(&court_id, &pda, &challenger);
            proc.execute(&to_ix, &challenger)
                .map_err(|e| format!("CLAIM_TIMEOUT(Y) failed: {e:?}"))?;
            finalize(&mut proc, CaseKind::Unselected, None, None, None)?
        } else {
            let defense = row_defense.expect("checked above");
            proc.advance_slot(1);
            let (y_val, open_y_raw) = defense
                .open_y_args(0, col_j)
                .ok_or_else(|| "packed row defense open_y_args failed".to_string())?;
            let open_y_ix =
                ix_d58_worker_open_y(&court_id, &pda, &worker_addr, y_val, &open_y_raw[8..]);
            proc.execute(&open_y_ix, &worker_addr)
                .map_err(|e| format!("WORKER_OPEN_Y failed: {e:?}"))?;

            proc.advance_slot(1);
            let (case_kind, _) = row_chal
                .select_case_args(0, col_j, y_val, force_case)
                .ok_or_else(|| "packed row select_case_args failed".to_string())?;
            let select_ix = match case_kind {
                CaseKind::CaseBMatmul => ix_d58_select_case_b(
                    &court_id,
                    &pda,
                    &challenger,
                    &row_model.w_col_trees[col_j].root(),
                    &row_model.w_mat_tree.prove_bytes(col_j),
                ),
                CaseKind::CaseAPacking => ix_d58_select_case_a(
                    &court_id,
                    &pda,
                    &challenger,
                    &row_model.h_col_trees[col_j].root(),
                    &row_chal.ksk_row_trees[0].root(),
                    &row_model.h_mat_tree.prove_bytes(col_j),
                    &row_chal.ksk_top_tree.prove_bytes(0),
                ),
                CaseKind::Unselected => return Err("select_case produced Unselected".into()),
            };
            proc.execute(&select_ix, &challenger)
                .map_err(|e| format!("SELECT_CASE failed: {e:?}"))?;

            if matches!(strategy, WorkerCourtStrategy::WithholdCoarse) {
                proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
                let to_ix = ix_d58_claim_timeout(&court_id, &pda, &challenger);
                proc.execute(&to_ix, &challenger)
                    .map_err(|e| format!("CLAIM_TIMEOUT(Coarse) failed: {e:?}"))?;
                finalize(&mut proc, case_kind, None, None, None)?
            } else {
                let rounds = local_coarse_rounds(
                    &mut proc, &row_chal, defense, strategy, &court_id, &pda, &worker_addr, &challenger,
                )?;
                if let Some((worker_prefix, c_star)) = rounds {
                    if matches!(strategy, WorkerCourtStrategy::WithholdFine) {
                        proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
                        let to_ix = ix_d58_claim_timeout(&court_id, &pda, &challenger);
                        proc.execute(&to_ix, &challenger)
                            .map_err(|e| format!("CLAIM_TIMEOUT(Fine) failed: {e:?}"))?;
                        finalize(&mut proc, case_kind, Some(c_star), None, None)?
                    } else {
                        proc.advance_slot(1);
                        let (fine_vals, _) = StreamWorkerDefense::post_fine_args(
                            &worker_prefix,
                            worker_prefix.len() - 1,
                            c_star,
                        );
                        let fine_ix =
                            ix_d58_worker_post_fine(&court_id, &pda, &worker_addr, &fine_vals);
                        proc.execute(&fine_ix, &worker_addr)
                            .map_err(|e| format!("WORKER_POST_FINE failed: {e:?}"))?;
                        if proc.status() == Some(Dispute58Status::SlashWorker) {
                            finalize(&mut proc, case_kind, Some(c_star), None, None)?
                        } else {
                            proc.advance_slot(1);
                            if let Some((s_local, _)) = row_chal.resolve_bad_step_args(
                                proc.state(),
                                case_kind,
                                0,
                                col_j,
                                c_star,
                            ) {
                                let res_ix = row_chal.build_resolve_step_ix(
                                    &court_id,
                                    &pda,
                                    &challenger,
                                    case_kind,
                                    0,
                                    col_j,
                                    c_star,
                                    s_local,
                                )?;
                                proc.execute(&res_ix, &challenger)
                                    .map_err(|e| format!("RESOLVE_STEP failed: {e:?}"))?;
                                let s_global = c_star * FINE_STEPS + s_local;
                                finalize(
                                    &mut proc,
                                    case_kind,
                                    Some(c_star),
                                    Some(s_local),
                                    Some(s_global),
                                )?
                            } else {
                                // Honest worker: every step in chunk c_star MUST return StepMatchesHonest!
                                for s_local in 0..fine_vals.len() {
                                    let res_ix = row_chal.build_resolve_step_ix(
                                        &court_id,
                                        &pda,
                                        &challenger,
                                        case_kind,
                                        0,
                                        col_j,
                                        c_star,
                                        s_local,
                                    )?;
                                    let err = proc
                                        .execute(&res_ix, &challenger)
                                        .expect_err("honest packed step must never slash worker");
                                    if err != Dispute58Error::StepMatchesHonest {
                                        return Err(format!(
                                            "expected StepMatchesHonest on honest packed step {s_local}, got {err:?}"
                                        ));
                                    }
                                }
                                proc.advance_slot(ROUND_TIMEOUT_SLOTS + 1);
                                let to_ix = ix_d58_claim_timeout(&court_id, &pda, &worker_addr);
                                proc.execute(&to_ix, &worker_addr)
                                    .map_err(|e| format!("CLAIM_TIMEOUT(Exonerate) failed: {e:?}"))?;
                                finalize(&mut proc, case_kind, Some(c_star), None, None)?
                            }
                        }
                    }
                } else {
                    finalize(&mut proc, case_kind, None, None, None)?
                }
            }
        };

        Ok(PackedDispute58Outcome {
            row_slot,
            col_j,
            standalone_proof,
            ed448_verification,
            court_outcome,
        })
    }
}

// =================================================================================================
// Single-Root 16-Chunk-Shifted `Dispute58` Case A Court for `BSGS-Epoch-StreamReinsPIRe` (`8x4`)
// =================================================================================================

/// Canonical single-root (`H'_0`) `Dispute58` model commitments for `BSGS-Epoch-StreamReinsPIRe`.
///
/// Unlike legacy `PackedModelCommitments` (which must commit `R` distinct `H'_{W, packed, r}`
/// roots), `BSGS-Epoch-StreamReinsPIRe` is shift-equivariant under `U = X^{d_feat}` (`d_feat = 32`
/// = `2 * SUB_CHUNK`): **ONE single row-0 matrix root `h_mat_root = H'_0`** authenticates ALL
/// `T in {64, 128}` time-slots via 16-chunk remapping (`apply_resolve_case_a_step_shifted`) with
/// **0 extra Merkle path bytes**!
#[derive(Clone, Debug)]
pub struct BsgsModelCommitments {
    pub dim_k: usize,
    pub dim_n: usize,
    pub config: BsgsSubringConfig,
    pub case_a_len: usize,
    pub scale_mode: ScaleMode,
    pub scale_shift_s: i8,
    pub w_mat_tree: MerkleTree58,
    pub w_col_trees: Vec<MerkleTree58>,
    pub w_col_blocks: Vec<Vec<[u8; PTQ1_BLOCK_BYTES]>>,
    /// Single row-0 `H'_0` 2-level Merkle tree matching on-chain `h_mat_root` across all `0..T`.
    pub h0_mat_tree: MerkleTree58,
    pub h0_col_trees: Vec<MerkleTree58>,
    pub h0_col_chunks: Vec<Vec<[u8; PACKED58_SUB16_BYTES]>>,
    pub h0_cols: Vec<Vec<u64>>,
}

impl BsgsModelCommitments {
    /// Build single-root (`H'_0`) `Dispute58` commitments from `.ptq1` tiles and extracted row-0
    /// `H'_0` columns (`dim_n` columns, each of length `(b1 + b2) * ell * n`).
    pub fn from_ptq1_and_h0_cols(
        ptq1_tiles: &[u8],
        dim_k: usize,
        dim_n: usize,
        config: BsgsSubringConfig,
        h0_cols: Vec<Vec<u64>>,
    ) -> Result<Self, String> {
        config.validate().map_err(|e| format!("invalid BsgsSubringConfig: {e:?}"))?;
        let case_a_len = config.num_ksk_polys() * config.n;
        if h0_cols.len() != dim_n || h0_cols.iter().any(|c| c.len() != case_a_len) {
            return Err(format!(
                "BSGS H'_0 shape mismatch: expected {dim_n} cols of length {case_a_len}"
            ));
        }
        let (w_mat_tree, w_col_trees, w_col_blocks) =
            build_w_mat_tree_from_ptq1_tiles(ptq1_tiles, dim_k, dim_n, true)
                .ok_or_else(|| "failed to build Dispute58 W matrix tree".to_string())?;
        let (h0_mat_tree, h0_col_trees, h0_col_chunks) = build_h_mat_tree(&h0_cols)
            .ok_or_else(|| "failed to build BSGS single-root H'_0 matrix tree".to_string())?;
        Ok(Self {
            dim_k,
            dim_n,
            config,
            case_a_len,
            scale_mode: ScaleMode::ColMaxNorm7Int,
            scale_shift_s: 0,
            w_mat_tree,
            w_col_trees,
            w_col_blocks,
            h0_mat_tree,
            h0_col_trees,
            h0_col_chunks,
            h0_cols,
        })
    }

    /// Build single-root (`H'_0`) `Dispute58` commitments directly from a compiled [`BsgsSubringServerLayer`].
    pub fn from_ptq1_and_server_layer(
        ptq1_tiles: &[u8],
        server: &BsgsSubringServerLayer,
    ) -> Result<Self, String> {
        let dim_k = server.public.k;
        let dim_n = server.public.n_cols;
        let mut h0_cols = Vec::with_capacity(dim_n);
        for j in 0..dim_n {
            let col = server
                .extract_h0_col(j)
                .map_err(|e| format!("extract_h0_col({j}): {e:?}"))?;
            h0_cols.push(col);
        }
        Self::from_ptq1_and_h0_cols(ptq1_tiles, dim_k, dim_n, server.public.config, h0_cols)
    }

    /// Build single-root (`H'_0`) `Dispute58` commitments directly from raw Bonsai `PTQ1_0` GGUF blocks.
    pub fn from_bonsai_ptq1_bsgs(
        raw_gguf_blocks: &[u8],
        server: &BsgsSubringServerLayer,
    ) -> Result<Self, String> {
        let (ptq1_tiles, _stats) =
            crate::gguf_import::transcode_tensor(raw_gguf_blocks, server.public.k, server.public.n_cols)
                .map_err(|e| format!("transcode_tensor for BSGS Dispute58: {e}"))?;
        Self::from_ptq1_and_server_layer(&ptq1_tiles, server)
    }

    #[inline]
    pub fn w_mat_root(&self) -> [u8; 32] {
        self.w_mat_tree.root()
    }

    /// The single row-0 `H'_0` matrix root matching `h_mat_root` on chain for EVERY time-slot `0..T`.
    #[inline]
    pub fn h_mat_root(&self) -> [u8; 32] {
        self.h0_mat_tree.root()
    }

    #[inline]
    pub const fn t_slots(&self) -> usize {
        self.config.t_slots()
    }
}

/// Complete single-root 16-chunk-shifted `Dispute58` Case A court outcome for a BSGS slice.
#[derive(Clone, Debug)]
pub struct BsgsCaseACourtOutcome {
    pub slice_offset: usize,
    pub row_t: usize,
    pub t_abs: usize,
    pub col_j: usize,
    pub h_mat_root: [u8; 32],
    pub ksk_root: [u8; 32],
    pub picked_chunk: usize,
    pub s_local: Option<usize>,
    pub s_global: Option<usize>,
    pub s_ksk: Option<usize>,
    pub negated: Option<bool>,
    /// Exact byte length of `OP_RESOLVE_CASE_A_STEP` payload (`1 + 2*116 + 2*d_hk*32`).
    pub resolve_args_bytes: usize,
    /// Extra Merkle path bytes over unshifted Case A — ALWAYS `0` for every `t_abs in 0..T`!
    pub extra_merkle_path_bytes: usize,
    pub verdict: Verdict,
    pub fault_kind: FaultKind,
}

/// Single-root 16-chunk-shifted `Dispute58` Case A challenger for `BSGS-Epoch-StreamReinsPIRe`.
pub struct BsgsStreamDisputeChallenger<'a> {
    pub model: &'a BsgsModelCommitments,
    pub query: BsgsSubringBatchQuery,
    pub ksk: BsgsSubringKskUpload,
    pub ksk_flat: Vec<u64>,
    pub ksk_top_tree: MerkleTree58,
    pub ksk_row_tree: MerkleTree58,
    pub ksk_chunks: Vec<[u8; PACKED58_SUB16_BYTES]>,
    pub response: BsgsSubringResponse,
    pub b_star_tree: MerkleTree58,
}

impl<'a> BsgsStreamDisputeChallenger<'a> {
    pub fn new(
        model: &'a BsgsModelCommitments,
        query: &BsgsSubringBatchQuery,
        ksk: &BsgsSubringKskUpload,
        response: &BsgsSubringResponse,
    ) -> Result<Self, String> {
        if query.k != model.dim_k
            || response.n_cols != model.dim_n
            || query.row_offset != response.row_offset
            || query.active_rows != response.active_rows
            || query.active_rows == 0
            || query.row_offset + query.active_rows > model.t_slots()
            || !ksk.is_canonical(&model.config)
        {
            return Err("BSGS challenger shape or KSK mismatch".into());
        }
        let (ksk_top_tree, ksk_row_tree, ksk_chunks) = ksk
            .dispute58_ksk_tree()
            .ok_or_else(|| "failed to build BSGS Dispute58 KSK tree".to_string())?;
        let b_star_tree = response
            .dispute58_b_star_tree()
            .ok_or_else(|| "failed to build BSGS Dispute58 b* tree".to_string())?;
        Ok(Self {
            model,
            query: query.clone(),
            ksk: ksk.clone(),
            ksk_flat: ksk.flatten_polys(),
            ksk_top_tree,
            ksk_row_tree,
            ksk_chunks,
            response: response.clone(),
            b_star_tree,
        })
    }

    pub fn honest_y_cell(&self, dr: usize, col_j: usize) -> Option<u64> {
        let dots = eval_case_b_column_dots(
            &self.query.b_packed,
            self.model.dim_k,
            dr,
            self.model.w_col_blocks.get(col_j)?,
            self.model.scale_mode,
            self.model.scale_shift_s,
        )?;
        complete_dot_total(&dots)
    }

    /// Exact shifted Case A packing value `<H'_0[col_j], U^{-(slice_offset + dr)} ksk> mod Q_STREAM`
    /// evaluated strictly from the single row-0 `H'_0` column via 16-chunk shift remapping.
    pub fn honest_packing_cell(&self, dr: usize, col_j: usize) -> Option<u64> {
        let h0 = self.model.h0_cols.get(col_j)?;
        let t_abs = self.query.row_offset.checked_add(dr)?;
        let dots = case_a_shifted_step_dots(
            h0,
            &self.ksk_flat,
            self.model.config.n,
            self.model.config.d_feat,
            t_abs,
        )?;
        complete_dot_total(&dots)
    }

    /// Locate the first slice cell `(dr, col_j)` whose `b*` disagrees with honest `Y + <H'_0, U^{-t_abs} ksk>`.
    pub fn locate_bad_cell(&self) -> Option<(usize, usize)> {
        for dr in 0..self.query.active_rows {
            for col_j in 0..self.model.dim_n {
                let y_h = self.honest_y_cell(dr, col_j)?;
                let p_h = self.honest_packing_cell(dr, col_j)?;
                if self.response.b_star[dr * self.model.dim_n + col_j] != addq58(y_h, p_h) {
                    return Some((dr, col_j));
                }
            }
        }
        None
    }

    /// Build exact single-root shifted `OP_RESOLVE_CASE_A_STEP` payload for `(dr, col_j, c_star, s_local)`.
    ///
    /// Returns `(args_bytes, s_ksk, negated)` where `args_bytes.len() == 1 + 2 * 116 + 2 * d_hk * 32`
    /// (**0 extra Merkle path bytes** for EVERY `t_abs = slice_offset + dr in 0..T`!).
    pub fn build_case_a_shifted_resolve_args(
        &self,
        dr: usize,
        col_j: usize,
        c_star: usize,
        s_local: usize,
    ) -> Result<(Vec<u8>, usize, bool), String> {
        let s = c_star * FINE_STEPS + s_local;
        let chunks_per_poly = self.model.config.n / SUB_CHUNK;
        let chunks_per_step = self.model.config.d_feat / SUB_CHUNK;
        let t_abs = self.query.row_offset + dr;
        let (s_ksk, negated) =
            remap_case_a_subring_chunk16(s, chunks_per_poly, chunks_per_step, t_abs)
                .ok_or_else(|| format!("invalid subring shift remap at s={s}, t_abs={t_abs}"))?;
        let h_chunk = self
            .model
            .h0_col_chunks
            .get(col_j)
            .and_then(|c| c.get(s))
            .ok_or_else(|| format!("H'_0 chunk ({col_j}, {s}) out of range"))?;
        let k_chunk = self
            .ksk_chunks
            .get(s_ksk)
            .ok_or_else(|| format!("KSK chunk {s_ksk} out of range"))?;
        let h_path = self.model.h0_col_trees[col_j].prove_bytes(s);
        let k_path = self.ksk_row_tree.prove_bytes(s_ksk);
        let mut args = Vec::with_capacity(1 + 2 * PACKED58_SUB16_BYTES + h_path.len() + k_path.len());
        args.push(s_local as u8);
        args.extend_from_slice(h_chunk);
        args.extend_from_slice(k_chunk);
        args.extend_from_slice(&h_path);
        args.extend_from_slice(&k_path);
        Ok((args, s_ksk, negated))
    }

    /// Drive the full single-root 16-chunk-shifted 2-round `(Coarse, Fine)` `Dispute58` Case A
    /// court (`apply_resolve_case_a_step_shifted`) using ONE single row-0 `h_mat_root` (`H'_0`)
    /// and ONE `ksk_root` with **0 extra Merkle path bytes** across all `t_abs in 0..T`!
    #[allow(clippy::too_many_arguments)]
    pub fn drive_case_a_single_root_dispute58(
        &self,
        receipt_digest: [u8; 32],
        challenger: [u8; 32],
        worker: [u8; 32],
        worker_y_slice: &[u64],
        start_slot: u64,
        strategy: WorkerCourtStrategy,
        explicit_cell: Option<(usize, usize)>,
    ) -> Result<BsgsCaseACourtOutcome, String> {
        let cells = self.query.active_rows.checked_mul(self.model.dim_n)
            .ok_or("BSGS cell count overflow")?;
        if worker_y_slice.len() != cells {
            return Err(format!("BSGS worker Y length {}, expected {cells}", worker_y_slice.len()));
        }
        if self.response.b_star.len() != cells {
            return Err("BSGS response length mismatch".into());
        }
        // At most two coarse windows, one fine round, and a timeout.
        start_slot.checked_add(ROUND_TIMEOUT_SLOTS + 10).ok_or("BSGS slot overflow")?;
        let (dr, col_j) = match explicit_cell {
            Some(c) => c,
            None => self
                .locate_bad_cell()
                .ok_or_else(|| "no disagreeing cell in BsgsSubringResponse".to_string())?,
        };
        if dr >= self.query.active_rows || col_j >= self.model.dim_n {
            return Err("BSGS disputed cell out of bounds".into());
        }
        let y_tree = build_y58_tree(worker_y_slice)
            .ok_or_else(|| "failed to build BSGS y_tree".to_string())?;
        let query_root = self
            .query
            .dispute58_query_root()
            .ok_or_else(|| "failed to build BSGS query_root".to_string())?;
        let h_mat_root = self.model.h_mat_root();
        let ksk_root = self.ksk_top_tree.root();
        let b_star_root = self.b_star_tree.root();
        let cell = dr * self.model.dim_n + col_j;
        let b_star_val = self.response.b_star[cell];

        let b_star_path = self.b_star_tree.prove_bytes(cell);
        verify_b_star_opening(
            sha256v,
            &b_star_root,
            self.query.active_rows as u32,
            self.model.dim_n as u32,
            dr as u32,
            col_j as u32,
            b_star_val,
            &b_star_path,
        )
        .map_err(|e| format!("verify_b_star_opening: {e:?}"))?;

        let shift = CaseASubringShift {
            ring_n: self.model.config.n,
            d_feat: self.model.config.d_feat,
            slice_offset: self.query.row_offset,
        };
        let packed_m_rows = encode_packed_m_rows(self.query.active_rows as u32, Some(shift))
            .ok_or_else(|| "failed to pack BSGS CaseASubringShift into m_rows".to_string())?;
        let mut st = vec![0u8; DISPUTE58_STATE_LEN];
        init_dispute_state(
            &mut st,
            &OpenDisputeParams {
                scale_mode: self.model.scale_mode,
                scale_shift_s: self.model.scale_shift_s,
                bump: 0,
                receipt_digest,
                challenger,
                worker,
                source_record: [0u8; 32],
                w_matrix_root: self.model.w_mat_root(),
                h_matrix_root: h_mat_root,
                query_root,
                ksk_root,
                y_root: y_tree.root(),
                b_star_root,
                m_rows: packed_m_rows,
                dim_k: self.model.dim_k as u32,
                dim_n: self.model.dim_n as u32,
                case_a_len: self.model.case_a_len as u32,
            },
            Some((dr as u32, col_j as u32, b_star_val)),
            start_slot,
        )
        .map_err(|e| format!("init_dispute_state: {e:?}"))?;

        let t_abs = self.query.row_offset.checked_add(dr).ok_or("BSGS row overflow")?;
        let timeout = |st: &mut [u8], picked_chunk, expected| {
            let deadline = state_u64(st, off::DEADLINE_SLOT);
            apply_claim_timeout(st, deadline.checked_add(1).ok_or("BSGS timeout overflow")?)
                .map_err(|e| format!("BSGS worker timeout: {e:?}"))?;
            if check_state_magic(st) != Ok(Dispute58Status::SlashWorker)
                || decode_fault_kind(st[off::FAULT_KIND]) != Some(expected)
            {
                return Err("wrong BSGS timeout verdict".to_string());
            }
            Ok(BsgsCaseACourtOutcome {
                slice_offset: self.query.row_offset,
                row_t: dr,
                t_abs,
                col_j,
                h_mat_root,
                ksk_root,
                picked_chunk,
                s_local: None,
                s_global: None,
                s_ksk: None,
                negated: None,
                resolve_args_bytes: 0,
                extra_merkle_path_bytes: 0,
                verdict: Verdict::SlashWorker,
                fault_kind: expected,
            })
        };
        if matches!(strategy, WorkerCourtStrategy::WithholdY) {
            return timeout(&mut st, 0, FaultKind::WorkerTimeoutY);
        }
        let y_val = worker_y_slice[cell];
        let mut open_y = Vec::with_capacity(8 + y_tree.depth * 32);
        open_y.extend_from_slice(&y_val.to_le_bytes());
        open_y.extend_from_slice(&y_tree.prove_bytes(cell));
        apply_worker_open_y(sha256v, &mut st, &open_y, start_slot + 2)
            .map_err(|e| format!("apply_worker_open_y: {e:?}"))?;

        // Select Case A against the SINGLE row-0 h_mat_root (`H'_0`) and single ksk_row_root (row 0)!
        let mut sel = Vec::new();
        sel.push(CaseKind::CaseAPacking as u8);
        sel.extend_from_slice(&self.model.h0_col_trees[col_j].root());
        sel.extend_from_slice(&self.ksk_row_tree.root());
        sel.extend_from_slice(&self.model.h0_mat_tree.prove_bytes(col_j));
        sel.extend_from_slice(&self.ksk_top_tree.prove_bytes(0));
        apply_select_case(sha256v, &mut st, &sel, start_slot + 3)
            .map_err(|e| format!("apply_select_case(CaseA): {e:?}"))?;

        if matches!(strategy, WorkerCourtStrategy::WithholdCoarse) {
            return timeout(&mut st, 0, FaultKind::WorkerTimeoutCoarse);
        }
        let honest_dots = shifted_court_dots(&st, &self.model.h0_cols[col_j], &self.ksk_flat)?;
        let total_steps = honest_dots.len();
        let target_sum = subq58(b_star_val, y_val);
        let (honest_prefix, _) = build_prefix_coarse_window_q58(&honest_dots, 0, 0);
        let honest_total = *honest_prefix.last().unwrap_or(&0);
        let lie_step = match strategy {
            WorkerCourtStrategy::BestDefense { lie_step } => lie_step % total_steps,
            WorkerCourtStrategy::WithholdFine => 0, // Reach the fine round with a valid boundary.
            _ => return Err("unexpected BSGS worker round".into()),
        };
        let mut worker_dots = honest_dots.clone();
        if target_sum != honest_total {
            let delta = subq58(target_sum, honest_total);
            worker_dots[lie_step] = addq58(worker_dots[lie_step], delta);
        }
        let (worker_prefix, _) = build_prefix_coarse_window_q58(&worker_dots, 0, 0);
        let mut slot_cursor = start_slot + 4;
        while check_state_magic(&st).map_err(|e| format!("status: {e:?}"))?
            == Dispute58Status::WaitingWorkerCoarse
        {
            let lvl = st[off::COARSE_LEVEL];
            let sup = st[off::SUPER_CHUNK];
            let (_, honest_coarse) = build_prefix_coarse_window_q58(&honest_dots, lvl, sup);
            let (_, worker_coarse) = build_prefix_coarse_window_q58(&worker_dots, lvl, sup);
            let coarse_bytes = encode_u64_le_vec(&worker_coarse);
            apply_worker_post_coarse(&mut st, &coarse_bytes, slot_cursor)
                .map_err(|e| format!("apply_worker_post_coarse: {e:?}"))?;
            slot_cursor += 1;
            let pick = find_first_bad_coarse_chunk(&honest_coarse, &worker_coarse).unwrap_or(0);
            apply_challenger_pick_chunk(&mut st, &(pick as u32).to_le_bytes(), slot_cursor)
                .map_err(|e| format!("apply_challenger_pick_chunk: {e:?}"))?;
            slot_cursor += 1;
        }
        let c_star = global_picked_chunk(&st);

        if matches!(strategy, WorkerCourtStrategy::WithholdFine) {
            return timeout(&mut st, c_star, FaultKind::WorkerTimeoutFine);
        }
        let fine_vals = extract_fine_slice_q58(&worker_prefix, total_steps, c_star);
        let honest_fine = extract_fine_slice_q58(&honest_prefix, total_steps, c_star);
        let fine_bytes = encode_u64_le_vec(&fine_vals);
        apply_worker_post_fine(&mut st, &fine_bytes, slot_cursor)
            .map_err(|e| format!("apply_worker_post_fine: {e:?}"))?;
        slot_cursor += 1;

        let expected_unshifted_bytes = 1 + 2 * PACKED58_SUB16_BYTES + 2 * tree_depth(total_steps) * 32;

        if let Some(s_local) = find_first_bad_fine_step(&fine_vals, &honest_fine) {
            let (res_args, s_ksk, negated) =
                self.build_case_a_shifted_resolve_args(dr, col_j, c_star, s_local)?;
            let resolve_args_bytes = res_args.len();
            apply_resolve_case_a_step(sha256v, &mut st, &res_args, slot_cursor)
                .map_err(|e| format!("apply_resolve_case_a_step(shifted): {e:?}"))?;
            let status = check_state_magic(&st).map_err(|e| format!("status: {e:?}"))?;
            let fault_kind = decode_fault_kind(st[off::FAULT_KIND]).unwrap_or(FaultKind::None);
            let verdict = match status {
                Dispute58Status::SlashWorker => Verdict::SlashWorker,
                Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
                other => return Err(format!("unexpected terminal BSGS dispute status: {other:?}")),
            };
            Ok(BsgsCaseACourtOutcome {
                slice_offset: self.query.row_offset,
                row_t: dr,
                t_abs,
                col_j,
                h_mat_root,
                ksk_root,
                picked_chunk: c_star,
                s_local: Some(s_local),
                s_global: Some(c_star * FINE_STEPS + s_local),
                s_ksk: Some(s_ksk),
                negated: Some(negated),
                resolve_args_bytes,
                extra_merkle_path_bytes: resolve_args_bytes.saturating_sub(expected_unshifted_bytes),
                verdict,
                fault_kind,
            })
        } else {
            // Honest worker: every step in chunk c_star MUST return StepMatchesHonest!
            let mut measured_bytes = expected_unshifted_bytes;
            for s_local in 0..fine_vals.len() {
                let (res_args, _, _) =
                    self.build_case_a_shifted_resolve_args(dr, col_j, c_star, s_local)?;
                measured_bytes = res_args.len();
                let err = apply_resolve_case_a_step(
                    sha256v,
                    &mut st,
                    &res_args,
                    slot_cursor,
                )
                .expect_err("honest BSGS shifted Case A step must never slash worker");
                if err != Dispute58Error::StepMatchesHonest {
                    return Err(format!(
                        "expected StepMatchesHonest on honest BSGS step {s_local}, got {err:?}"
                    ));
                }
            }
            apply_claim_timeout(&mut st, slot_cursor + ROUND_TIMEOUT_SLOTS + 1)
                .map_err(|e| format!("apply_claim_timeout(Exonerate): {e:?}"))?;
            let status = check_state_magic(&st).map_err(|e| format!("status: {e:?}"))?;
            let verdict = match status {
                Dispute58Status::ExonerateWorker => Verdict::ExonerateWorker,
                other => return Err(format!("expected ExonerateWorker, got {other:?}")),
            };
            Ok(BsgsCaseACourtOutcome {
                slice_offset: self.query.row_offset,
                row_t: dr,
                t_abs,
                col_j,
                h_mat_root,
                ksk_root,
                picked_chunk: c_star,
                s_local: None,
                s_global: None,
                s_ksk: None,
                negated: None,
                resolve_args_bytes: measured_bytes,
                extra_merkle_path_bytes: measured_bytes.saturating_sub(expected_unshifted_bytes),
                verdict,
                fault_kind: FaultKind::None,
            })
        }
    }
}

#[cfg(test)]
mod tests {
    mod meter;
    mod restart;

    use super::*;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use dark_pouw::stream_reinspire::{h_col_root, h_matrix_root, StreamSession};
    use dark_pouw::xof::SeedSource;
    use dreggference_wire::col_dispute::ptq1_0_encode;

    #[test]
    fn court_total_includes_the_second_coarse_window() {
        use dreggference_wire::col_dispute::dispute58::SUPER_CHUNK_STEPS;
        let mut dots = vec![0; SUPER_CHUNK_STEPS + 1];
        dots[0] = 2;
        dots[SUPER_CHUNK_STEPS] = 5;
        assert_eq!(build_prefix_coarse_window_q58(&dots, 0, 0).1.last(), Some(&2));
        assert_eq!(build_prefix_coarse_window_q58(&dots, 0, 1).1.last(), Some(&7));
        assert_eq!(complete_dot_total(&dots), Some(7));
        assert_eq!(complete_dot_total(&[]), None);
    }

    #[test]
    fn staged_receipt_reopens_after_every_lost_upload_reply() {
        use dreggference_wire::pq_receipt::{decode_write, ix, MldsaJobHeader, MldsaJobKind};

        struct Ledger {
            header: MldsaJobHeader,
            account: Option<Vec<u8>>,
            landed: Vec<u8>,
            fail_after: usize,
        }
        impl DisputeTxExecutor for Ledger {
            fn submit(&mut self, ixs: &[Instruction], signer: &dyn SolSigner) -> Result<(), DisputeTxError> {
                let call = ixs.last().unwrap();
                let op = call.data[0];
                assert_eq!(signer.pubkey().to_bytes(), self.header.owner);
                match op {
                    ix::OPEN_MLDSA_RECEIPT_JOB => {
                        assert!(self.account.is_none());
                        assert_eq!(&call.data[1..], &self.header.receipt_digest);
                        let mut data = vec![0; pq_job::LEN];
                        self.header.pack(&mut data).unwrap();
                        self.account = Some(data);
                    }
                    ix::WRITE_MLDSA_RECEIPT_JOB => {
                        let data = self.account.as_mut().unwrap();
                        assert_eq!(data[pq_job::STATE], pq_job_state::WRITING);
                        let (at, bytes) = decode_write(&call.data[1..]).unwrap();
                        let start = pq_job::PAYLOAD + at;
                        data[start..start + bytes.len()].copy_from_slice(bytes);
                    }
                    ix::STEP_MLDSA_RECEIPT_JOB => {
                        let data = self.account.as_mut().unwrap();
                        let att = PqAttestation::read(&data[pq_job::PAYLOAD..]).unwrap();
                        // Check the actual accumulated signature at the first step.
                        assert!(att.verify(&self.header.receipt_digest));
                        data[pq_job::STATE] = match data[pq_job::STATE] {
                            pq_job_state::WRITING => pq_job_state::RUNNING,
                            pq_job_state::RUNNING => pq_job_state::ACCEPTED,
                            state => panic!("unexpected job state {state}"),
                        };
                    }
                    _ => panic!("unexpected opcode {op}"),
                }
                self.landed.push(op);
                if self.landed.len() == self.fail_after {
                    return Err(DisputeTxError::Transport("lost confirmed reply".into()));
                }
                Ok(())
            }
            fn account_data(&self, _: &Address) -> Result<Option<Vec<u8>>, String> {
                Ok(self.account.clone())
            }
            fn current_slot(&self) -> Result<u64, String> { unreachable!() }
            fn wait_until_slot(&mut self, _: u64) -> Result<(), String> { unreachable!() }
        }

        let program = Address::new_from_array([8; 32]);
        let operator = Address::new_from_array([7; 32]);
        let challenger = Keypair::new();
        let digest = [6; 32];
        let attestation = ReceiptPqKey::from_xi(&[5; 32]).attest(&digest);
        let header = MldsaJobHeader {
            kind: MldsaJobKind::StreamReceipt,
            state: pq_job_state::WRITING,
            bump: 1,
            owner: challenger.pubkey().to_bytes(),
            operator: operator.to_bytes(),
            receipt_digest: digest,
            cluster_genesis: [0; 32],
        };
        let drive = |exec: &mut Ledger| ensure_receipt_job(
            exec, &mut CourtTxLog::default(), &program, &challenger, &operator, &digest, &attestation, 2,
        );
        let writes = ixs_write_mldsa_receipt_job(&program, &challenger.pubkey(), &digest, &attestation);
        let mut expected = vec![ix::OPEN_MLDSA_RECEIPT_JOB];
        expected.extend(writes.iter().map(|_| ix::WRITE_MLDSA_RECEIPT_JOB));
        expected.extend([ix::STEP_MLDSA_RECEIPT_JOB; 2]);
        for fail_after in 1..=expected.len() {
            let mut ledger = Ledger { header, account: None, landed: Vec::new(), fail_after };
            assert!(drive(&mut ledger).unwrap_err().contains("lost confirmed reply"));
            drive(&mut ledger).unwrap();
            drive(&mut ledger).unwrap();
            assert_eq!(ledger.landed, expected);
            assert_eq!(ledger.account.unwrap()[pq_job::STATE], pq_job_state::ACCEPTED);
        }
        let mut ledger = Ledger { header, account: None, landed: Vec::new(), fail_after: 1 };
        assert!(drive(&mut ledger).is_err());
        let wrong = MldsaJobHeader { kind: MldsaJobKind::FraudStatement, ..header };
        wrong.pack(ledger.account.as_mut().unwrap()).unwrap();
        assert!(drive(&mut ledger).unwrap_err().contains("identity mismatch"));
        let running = MldsaJobHeader { state: pq_job_state::RUNNING, ..header };
        running.pack(ledger.account.as_mut().unwrap()).unwrap();
        assert!(drive(&mut ledger).unwrap_err().contains("upload differs"));
        assert_eq!(ledger.landed, [ix::OPEN_MLDSA_RECEIPT_JOB]);
    }

    #[test]
    fn restart_progress_recovers_nonzero_chunk_and_rejects_inconsistent_state() {
        let mut st = vec![0u8; DISPUTE58_STATE_LEN];
        st[off::STATUS] = Dispute58Status::FinePosted as u8;
        st[off::CASE_KIND] = CaseKind::CaseBMatmul as u8;
        st[off::COARSE_COUNT] = 4;
        st[off::FINE_COUNT] = FINE_STEPS as u8;
        st[off::TOTAL_STEPS..off::TOTAL_STEPS + 4].copy_from_slice(&100u32.to_le_bytes());
        st[off::PICKED_CHUNK..off::PICKED_CHUNK + 4].copy_from_slice(&2u32.to_le_bytes());

        let (case, picked) = recover_court_progress(
            &st,
            Dispute58Status::FinePosted,
            CaseKind::Unselected,
            None,
        )
        .expect("restart must recover the selected case and nonzero picked chunk");
        assert_eq!(case, CaseKind::CaseBMatmul);
        assert_eq!(picked, Some(2));
        assert_eq!(
            recover_court_progress(&st, Dispute58Status::FinePosted, case, picked).unwrap(),
            (CaseKind::CaseBMatmul, Some(2))
        );
        assert!(recover_court_progress(
            &st,
            Dispute58Status::FinePosted,
            CaseKind::CaseAPacking,
            None,
        )
        .is_err());
        assert!(recover_court_progress(&st, Dispute58Status::FinePosted, case, Some(0)).is_err());

        let mut no_case = st.clone();
        no_case[off::CASE_KIND] = CaseKind::Unselected as u8;
        assert!(recover_court_progress(
            &no_case,
            Dispute58Status::FinePosted,
            CaseKind::Unselected,
            None,
        )
        .is_err());
        let mut bad_chunk = st.clone();
        bad_chunk[off::PICKED_CHUNK..off::PICKED_CHUNK + 4]
            .copy_from_slice(&4u32.to_le_bytes());
        assert!(recover_court_progress(
            &bad_chunk,
            Dispute58Status::FinePosted,
            CaseKind::Unselected,
            None,
        )
        .is_err());
        let mut bad_fine_count = st;
        bad_fine_count[off::FINE_COUNT] = 31;
        assert!(recover_court_progress(
            &bad_fine_count,
            Dispute58Status::FinePosted,
            CaseKind::Unselected,
            None,
        )
        .is_err());
    }

    pub(super) fn make_real_ptq1_worker(k: usize, n: usize, seed_init: u64) -> Ptq1MatrixWorker {
        let k_tiles = k / TILE;
        let n_tiles = n / TILE;
        let mut s = seed_init;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s
        };
        let mut tiles = Vec::with_capacity(k_tiles * n_tiles * TILE * (PTQ1_BLOCK_BYTES + 1));
        for _ in 0..k_tiles * n_tiles {
            let mut qs = [0u8; TILE];
            for c in 0..TILE {
                let mut trits = [0i8; 128];
                for t in &mut trits {
                    *t = ((next() % 3) as i8) - 1;
                }
                let q = ((next() % 7) as i8) + 1; // small exact integer scales in 1..=7
                let blk = ptq1_0_encode(&trits, q as u16);
                tiles.extend_from_slice(&blk);
                qs[c] = q as u8;
            }
            tiles.extend_from_slice(&qs);
        }
        Ptq1MatrixWorker::new_with_k(4, k as u32, n as u32)
            .unwrap()
            .with_weight_tiles(tiles)
            .unwrap()
    }

    #[test]
    fn e2e_real_stream_reinspire_58bit_case_b_case_a_row3_withholding_and_exoneration() {
        // Real 58-bit StreamReinsPIRe (ell=8, z_bits=8, Q_STREAM = 2^58 - 9*2^28 + 1) with 4 rows!
        let (ring_n, dim_k, dim_n, m_rows) = (128usize, 512usize, 128usize, 4usize);
        let params = StreamParams::insecure_test(ring_n); // exact 58-bit Q_STREAM, ell=8, z_bits=8
        assert_eq!(params.q_bits, 58);
        assert_eq!(params.ell, 8);
        let crs = [0x42u8; 32];
        let layer_idx = 0u64;

        // 1. Build real PTQ1_0 matrix worker, StreamServerLayer, and extract real H'_W via NTT!
        let ptq_worker = make_real_ptq1_worker(dim_k, dim_n, 0xE2E5_8001);
        let srv = StreamReinsPireServer::setup(&params, &crs, layer_idx, &ptq_worker, m_rows).unwrap();
        let h_cols = extract_h_prime_block_ntt(&params, &crs, layer_idx, &srv.weight, 0).unwrap();
        assert_eq!(h_cols.len(), dim_n);
        assert_eq!(h_cols[0].len(), params.ell * ring_n);

        // Verify byte-exact H'_W commitment parity between dark-pouw and Dispute58 host builder!
        let dpw_col_roots: Vec<[u8; 32]> = h_cols
            .iter()
            .map(|r| h_col_root(r).expect("valid H'_W column residues"))
            .collect();
        let dpw_h_root = h_matrix_root(&dpw_col_roots);
        let model_commits = StreamModelCommitments::from_ptq1_and_h_cols(
            ptq_worker.weight_tiles(),
            dim_k,
            dim_n,
            h_cols,
        )
        .unwrap();
        assert_eq!(model_commits.h_mat_root(), dpw_h_root);

        // 2. Real 4-row StreamSession + real encryption + real server scan!
        let entropy = SeedSource::FixedForBenchmark(b"e2e-dispute58-real-58bit");
        let session = StreamSession::new(&params, &crs, m_rows, &entropy).unwrap();
        let sketch = srv.build_direct_sketch().unwrap();
        let amp = srv.layer.public.x_abs_max().max(1).min(3);
        let mut x = Vec::with_capacity(m_rows * dim_k);
        for i in 0..m_rows * dim_k {
            let v = ((i as i64 * 17 + 3) % (2 * amp + 1)) - amp;
            x.push(v as i8);
        }
        let (query, pending) = session.encrypt(&srv.layer.public, &x).unwrap();
        let prestaged = srv.prestage(session.upload()).unwrap();
        let (honest_resp, honest_scan) = srv.respond(&query, &prestaged).unwrap();

        // Confirm honest StreamReinsPIRe decrypts to exact X * W!
        let decrypted = session
            .verify_and_decrypt(
                pending,
                &srv.layer.public,
                &honest_resp,
                &srv.mask_public,
                &sketch,
            )
            .expect("honest StreamReinsPIRe response must decrypt cleanly");
        assert_eq!(decrypted.len(), m_rows * dim_n);

        // 3. Client signs real QAUTH; Worker produces & signs real StreamReceipt!
        let client_sk = SigningKey::from_bytes(&[0x33; 32]);
        let worker_sk = SigningKey::from_bytes(&[0x77; 32]);
        let channel = [0xC5; 32];
        let min_slot = 10_000u64;
        let issued_slot = 10_002u64;
        let fee = 5_000u64;
        let qauth = SignedStreamQueryAuth::sign(
            channel,
            1,
            &query,
            session.upload(),
            min_slot,
            fee,
            &client_sk,
        )
        .unwrap();
        assert!(qauth.verify());

        let (honest_signed, honest_defense) = produce_signed_stream_receipt_from_scan(
            channel,
            1,
            0,
            1,
            issued_slot,
            fee,
            &query,
            session.upload(),
            &honest_resp,
            &honest_scan,
            &worker_sk,
            &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
        )
        .unwrap();
        assert!(honest_signed
            .verify_against_client_auth(&qauth, &honest_resp, 10_005, 10)
            .is_ok());

        // Verify SDK Ed25519 2-signature precompile instruction covers BOTH worker receipt & client QAUTH!
        let ed_ix = ix_stream_receipt_sig(
            &honest_signed.receipt,
            &honest_signed.worker_sig,
            &qauth.client_pubkey,
            qauth.min_slot,
            &qauth.signature,
        );
        let expected_attest = stream_attest_message(&honest_signed.digest());
        let expected_qauth = qauth.message();
        assert!(ed25519_ix_covers(
            &ed_ix.data,
            &[
                (&honest_signed.receipt.worker, &expected_attest),
                (&qauth.client_pubkey, &expected_qauth),
            ]
        ));

        // Verify P1-1 / P1-2: backdated issued_slot < min_slot & substituted query_root are rejected!
        {
            let mut backdated_r = honest_signed.receipt;
            backdated_r.issued_slot = min_slot - 1;
            let backdated = SignedStreamReceipt::sign(backdated_r, &worker_sk);
            assert!(backdated
                .verify_against_client_auth(&qauth, &honest_resp, 10_005, 10)
                .is_err());

            let mut sub_q_r = honest_signed.receipt;
            sub_q_r.query_root[0] ^= 0xFF;
            let sub_q = SignedStreamReceipt::sign(sub_q_r, &worker_sk);
            assert!(sub_q
                .verify_against_client_auth(&qauth, &honest_resp, 10_005, 10)
                .is_err());
        }

        // Helper to instantiate Dispute58 state and check OpenBondDisputeArgs + SDK PDA parity.
        let open_court_state = |signed: &SignedStreamReceipt,
                                chal: &StreamDisputeChallenger,
                                row_t: usize,
                                col_j: usize,
                                slot: u64|
         -> Vec<u8> {
            let bond_args = chal.build_open_bond_args(signed, &qauth, row_t, col_j, None, None, true);
            let enc = bond_args.encode();
            let dec = OpenBondDisputeArgsRef::decode(&enc[1..]).unwrap();
            assert_eq!(dec.client_pubkey, qauth.client_pubkey);
            assert_eq!(dec.min_slot, qauth.min_slot);
            assert_eq!(dec.qauth_message(), qauth.message());

            let court_id = Address::new_from_array([0xDD; 32]);
            let prog_id = Address::new_from_array([0xEE; 32]);
            let chal_addr = Address::new_from_array([0x22; 32]);
            let worker_addr = Address::new_from_array(signed.receipt.worker);
            let ix = ix_open_bond_dispute(&prog_id, &court_id, &chal_addr, &bond_args);
            let (expected_pda, bump) =
                dispute58_program_pda(&court_id, &prog_id, &worker_addr, &signed.digest(), &chal_addr);
            assert_eq!(ix.accounts[5].pubkey, expected_pda);

            let (b_val, b_path) = chal.open_b_star(row_t, col_j);
            verify_b_star_opening(
                sha256v,
                &signed.receipt.b_star_root,
                m_rows as u32,
                dim_n as u32,
                row_t as u32,
                col_j as u32,
                b_val,
                &b_path,
            )
            .unwrap();
            let mut st = vec![0u8; DISPUTE58_STATE_LEN];
            init_dispute_state(
                &mut st,
                &OpenDisputeParams {
                    bump,
                    scale_mode: model_commits.scale_mode,
                    scale_shift_s: model_commits.scale_shift_s,
                    receipt_digest: signed.digest(),
                    worker: signed.receipt.worker,
                    challenger: [0x22; 32],
                    source_record: [0u8; 32],
                    w_matrix_root: model_commits.w_mat_root(),
                    h_matrix_root: model_commits.h_mat_root(),
                    query_root: signed.receipt.query_root,
                    ksk_root: signed.receipt.ksk_root,
                    y_root: signed.receipt.y_root,
                    b_star_root: signed.receipt.b_star_root,
                    m_rows: m_rows as u32,
                    dim_k: dim_k as u32,
                    dim_n: dim_n as u32,
                    case_a_len: model_commits.case_a_len as u32,
                },
                Some((row_t as u32, col_j as u32, b_val)),
                slot,
            )
            .unwrap();
            st
        };

        // =========================================================================================
        // Scenario 1: Case B Conviction (worker corrupts Y[2, 17] and b*[2, 17] by +1 mod Q_STREAM)
        // =========================================================================================
        {
            let (bad_row, bad_col) = (2usize, 17usize);
            let mut bad_y = honest_scan.y().to_vec();
            let mut bad_resp = honest_resp.clone();
            bad_y[bad_row * dim_n + bad_col] = addq58(bad_y[bad_row * dim_n + bad_col], 1);
            bad_resp.b_star[bad_row * dim_n + bad_col] =
                addq58(bad_resp.b_star[bad_row * dim_n + bad_col], 1);
            let bad_sketch = srv.build_direct_sketch().unwrap();
            assert!(!bad_sketch.verify_row(
                &srv.layer.public,
                &query.b[bad_row * dim_k..(bad_row + 1) * dim_k],
                &bad_resp.b_star[bad_row * dim_n..(bad_row + 1) * dim_n],
                &session.upload()[bad_row],
            ));

            let (bad_signed, bad_defense) = produce_signed_stream_receipt(
                channel,
                1,
                0,
                1,
                issued_slot,
                fee,
                &query,
                session.upload(),
                &bad_resp,
                &bad_y,
                &worker_sk,
                &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
            )
            .unwrap();
            assert!(bad_signed
                .verify_against_client_auth(&qauth, &bad_resp, 10_005, 10)
                .is_ok());

            let chal = StreamDisputeChallenger::new(
                &model_commits,
                &query,
                session.upload(),
                &bad_resp,
            )
            .unwrap();
            assert_eq!(chal.locate_bad_col(bad_row), Some(bad_col));

            let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 10_010);
            let (y_val, open_y_args) = bad_defense.open_y_args(bad_row, bad_col).unwrap();
            apply_worker_open_y(sha256v, &mut st, &open_y_args, 10_011).unwrap();

            let (case, sel_args) = chal
                .select_case_args(bad_row, bad_col, y_val, None)
                .unwrap();
            assert_eq!(case, CaseKind::CaseBMatmul);
            apply_select_case(sha256v, &mut st, &sel_args, 10_012).unwrap();

            // Cheating worker posts forged coarse + fine sums matching the wrong Y boundary.
            let mut fake_dots = bad_defense
                .case_b_dots(
                    bad_row,
                    &model_commits.w_col_blocks[bad_col],
                    model_commits.scale_mode,
                    model_commits.scale_shift_s,
                )
                .unwrap();
            fake_dots[11] = addq58(fake_dots[11], 1);
            let (fake_prefix, _, coarse_args) = StreamWorkerDefense::post_coarse_args(&fake_dots);
            apply_worker_post_coarse(&mut st, &coarse_args, 10_013).unwrap();

            let (c_star, pick_args) = chal
                .pick_bad_chunk_args(&st, case, bad_row, bad_col)
                .unwrap();
            apply_challenger_pick_chunk(&mut st, &pick_args, 10_014).unwrap();

            let (_, fine_args) =
                StreamWorkerDefense::post_fine_args(&fake_prefix, fake_dots.len(), c_star);
            apply_worker_post_fine(&mut st, &fine_args, 10_015).unwrap();

            let (s_local, res_args) = chal
                .resolve_bad_step_args(&st, case, bad_row, bad_col, c_star)
                .unwrap();
            assert_eq!(c_star * FINE_STEPS + s_local, 11);
            apply_resolve_case_b_step(sha256v, &mut st, &res_args, 10_016).unwrap();
            assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
            assert_eq!(st[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
        }

        // =========================================================================================
        // Scenario 2: Case A Conviction on `row = 3` (honest Y, corrupted packing b*[3, 5] + 3)
        // =========================================================================================
        {
            let (bad_row, bad_col) = (3usize, 5usize);
            let mut bad_resp = honest_resp.clone();
            bad_resp.b_star[bad_row * dim_n + bad_col] =
                addq58(bad_resp.b_star[bad_row * dim_n + bad_col], 3);
            let (bad_signed, bad_defense) = produce_signed_stream_receipt(
                channel,
                1,
                0,
                1,
                issued_slot,
                fee,
                &query,
                session.upload(),
                &bad_resp,
                honest_scan.y(),
                &worker_sk,
                &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
            )
            .unwrap();
            let chal = StreamDisputeChallenger::new(
                &model_commits,
                &query,
                session.upload(),
                &bad_resp,
            )
            .unwrap();
            assert_eq!(chal.locate_bad_col(bad_row), Some(bad_col));

            let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 20_010);
            let (y_val, open_y_args) = bad_defense.open_y_args(bad_row, bad_col).unwrap();
            apply_worker_open_y(sha256v, &mut st, &open_y_args, 20_011).unwrap();

            // Since Y is honest, challenger automatically selects Case A using ksk_row_root[3]!
            let (case, sel_args) = chal
                .select_case_args(bad_row, bad_col, y_val, None)
                .unwrap();
            assert_eq!(case, CaseKind::CaseAPacking);
            apply_select_case(sha256v, &mut st, &sel_args, 20_012).unwrap();

            // Cheating worker hides +3 at step 41 (chunk 1, local step 9) in coarse/fine.
            let mut fake_dots = bad_defense
                .case_a_dots(bad_row, &model_commits.h_cols[bad_col])
                .unwrap();
            assert_eq!(fake_dots.len(), params.ell * ring_n / SUB_CHUNK);
            fake_dots[41] = addq58(fake_dots[41], 3);
            let (fake_prefix, _, coarse_args) = StreamWorkerDefense::post_coarse_args(&fake_dots);
            apply_worker_post_coarse(&mut st, &coarse_args, 20_013).unwrap();

            let (c_star, pick_args) = chal
                .pick_bad_chunk_args(&st, case, bad_row, bad_col)
                .unwrap();
            assert_eq!(c_star, 1);
            apply_challenger_pick_chunk(&mut st, &pick_args, 20_014).unwrap();

            let (_, fine_args) =
                StreamWorkerDefense::post_fine_args(&fake_prefix, fake_dots.len(), c_star);
            apply_worker_post_fine(&mut st, &fine_args, 20_015).unwrap();

            let (s_local, res_args) = chal
                .resolve_bad_step_args(&st, case, bad_row, bad_col, c_star)
                .unwrap();
            assert_eq!(s_local, 9);
            apply_resolve_case_a_step(sha256v, &mut st, &res_args, 20_016).unwrap();
            assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
            assert_eq!(st[off::FAULT_KIND], FaultKind::CaseAStepFault as u8);
        }

        // =========================================================================================
        // Scenario 3: Honest Worker Exoneration (both Case B AND Case A on `row = 3`)
        // =========================================================================================
        for forced_case in [CaseKind::CaseBMatmul, CaseKind::CaseAPacking] {
            let (row_t, col_j) = (3usize, 11usize);
            let chal = StreamDisputeChallenger::new(
                &model_commits,
                &query,
                session.upload(),
                &honest_resp,
            )
            .unwrap();
            assert_eq!(chal.locate_bad_col(row_t), None);

            let mut st = open_court_state(&honest_signed, &chal, row_t, col_j, 30_010);
            let (y_val, open_y_args) = honest_defense.open_y_args(row_t, col_j).unwrap();
            apply_worker_open_y(sha256v, &mut st, &open_y_args, 30_011).unwrap();

            let (case, sel_args) = chal
                .select_case_args(row_t, col_j, y_val, Some(forced_case))
                .unwrap();
            apply_select_case(sha256v, &mut st, &sel_args, 30_012).unwrap();

            let honest_dots = match case {
                CaseKind::CaseBMatmul => honest_defense
                    .case_b_dots(
                        row_t,
                        &model_commits.w_col_blocks[col_j],
                        model_commits.scale_mode,
                        model_commits.scale_shift_s,
                    )
                    .unwrap(),
                CaseKind::CaseAPacking => honest_defense
                    .case_a_dots(row_t, &model_commits.h_cols[col_j])
                    .unwrap(),
                CaseKind::Unselected => unreachable!(),
            };
            let (honest_prefix, _, coarse_args) =
                StreamWorkerDefense::post_coarse_args(&honest_dots);
            apply_worker_post_coarse(&mut st, &coarse_args, 30_013).unwrap();
            // Honest coarse sums match everywhere, so challenger has NO bad chunk!
            assert!(chal.pick_bad_chunk_args(&st, case, row_t, col_j).is_none());

            // Frivolous challenger picks chunk 0 anyway; honest worker posts fine sums.
            apply_challenger_pick_chunk(&mut st, &0u32.to_le_bytes(), 30_014).unwrap();
            let (fine_vals, fine_args) =
                StreamWorkerDefense::post_fine_args(&honest_prefix, honest_dots.len(), 0);
            apply_worker_post_fine(&mut st, &fine_args, 30_015).unwrap();
            assert!(chal
                .resolve_bad_step_args(&st, case, row_t, col_j, 0)
                .is_none());

            // Attempting to resolve ANY step in chunk 0 MUST fail with StepMatchesHonest!
            for s_local in 0..fine_vals.len() {
                let res_args = chal
                    .resolve_step_args_at(case, row_t, col_j, 0, s_local)
                    .unwrap();
                let res = match case {
                    CaseKind::CaseBMatmul => {
                        apply_resolve_case_b_step(sha256v, &mut st, &res_args, 30_016)
                    }
                    CaseKind::CaseAPacking => {
                        apply_resolve_case_a_step(sha256v, &mut st, &res_args, 30_016)
                    }
                    CaseKind::Unselected => unreachable!(),
                };
                assert_eq!(res, Err(Dispute58Error::StepMatchesHonest));
            }
            // Challenger times out -> Honest worker EXONERATED!
            apply_claim_timeout(&mut st, 30_015 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
            assert_eq!(st[off::STATUS], Dispute58Status::ExonerateWorker as u8);
            assert_eq!(st[off::FAULT_KIND], FaultKind::ChallengerTimeoutStep as u8);
        }

        // =========================================================================================
        // Scenario 4: Data-Withholding Cheating Worker on Real 58-bit StreamReinsPIRe (100% Slashed!)
        // =========================================================================================
        {
            let (bad_row, bad_col) = (1usize, 9usize);
            let mut bad_y = honest_scan.y().to_vec();
            let mut bad_resp = honest_resp.clone();
            bad_y[bad_row * dim_n + bad_col] = addq58(bad_y[bad_row * dim_n + bad_col], 7);
            bad_resp.b_star[bad_row * dim_n + bad_col] =
                addq58(bad_resp.b_star[bad_row * dim_n + bad_col], 7);
            let (bad_signed, bad_defense) = produce_signed_stream_receipt(
                channel,
                1,
                0,
                1,
                issued_slot,
                fee,
                &query,
                session.upload(),
                &bad_resp,
                &bad_y,
                &worker_sk,
                &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
            )
            .unwrap();
            let chal = StreamDisputeChallenger::new(
                &model_commits,
                &query,
                session.upload(),
                &bad_resp,
            )
            .unwrap();
            assert_eq!(chal.locate_bad_col(bad_row), Some(bad_col));

            // 4a: Worker withholds Y opening -> slashed by WorkerTimeoutY.
            {
                let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 40_000);
                apply_claim_timeout(&mut st, 40_000 + WORKER_ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::WorkerTimeoutY as u8);
            }

            // 4b: Worker opens Y, then withholds coarse prefix sums -> slashed by WorkerTimeoutCoarse.
            {
                let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 41_000);
                let (y_val, open_y_args) = bad_defense.open_y_args(bad_row, bad_col).unwrap();
                apply_worker_open_y(sha256v, &mut st, &open_y_args, 41_001).unwrap();
                let (_, sel_args) = chal
                    .select_case_args(bad_row, bad_col, y_val, None)
                    .unwrap();
                apply_select_case(sha256v, &mut st, &sel_args, 41_002).unwrap();
                apply_claim_timeout(&mut st, 41_002 + WORKER_ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::WorkerTimeoutCoarse as u8);
            }

            // 4c: Worker posts bogus coarse sums with correct endpoint, then withholds fine sums -> WorkerTimeoutFine.
            {
                let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 42_000);
                let (y_val, open_y_args) = bad_defense.open_y_args(bad_row, bad_col).unwrap();
                apply_worker_open_y(sha256v, &mut st, &open_y_args, 42_001).unwrap();
                let (case, sel_args) = chal
                    .select_case_args(bad_row, bad_col, y_val, None)
                    .unwrap();
                apply_select_case(sha256v, &mut st, &sel_args, 42_002).unwrap();
                // dim_k = 512 => 32 steps => 1 coarse chunk! Coarse[1] == claimed y_val.
                let coarse_bytes = encode_u64_le_vec(&[y_val]);
                apply_worker_post_coarse(&mut st, &coarse_bytes, 42_003).unwrap();
                let (_, pick_args) = chal
                    .pick_bad_chunk_args(&st, case, bad_row, bad_col)
                    .unwrap();
                apply_challenger_pick_chunk(&mut st, &pick_args, 42_004).unwrap();
                apply_claim_timeout(&mut st, 42_004 + WORKER_ROUND_TIMEOUT_SLOTS + 1).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::WorkerTimeoutFine as u8);
            }

            // 4d: Worker posts random internal fine sums matching endpoints -> convicted via public openings!
            {
                let mut st = open_court_state(&bad_signed, &chal, bad_row, bad_col, 43_000);
                let (y_val, open_y_args) = bad_defense.open_y_args(bad_row, bad_col).unwrap();
                apply_worker_open_y(sha256v, &mut st, &open_y_args, 43_001).unwrap();
                let (case, sel_args) = chal
                    .select_case_args(bad_row, bad_col, y_val, None)
                    .unwrap();
                apply_select_case(sha256v, &mut st, &sel_args, 43_002).unwrap();
                apply_worker_post_coarse(&mut st, &encode_u64_le_vec(&[y_val]), 43_003).unwrap();
                let (c_star, pick_args) = chal
                    .pick_bad_chunk_args(&st, case, bad_row, bad_col)
                    .unwrap();
                apply_challenger_pick_chunk(&mut st, &pick_args, 43_004).unwrap();
                let mut bogus_fine = vec![0u64; dim_k / SUB_CHUNK];
                for (idx, slot) in bogus_fine.iter_mut().enumerate() {
                    *slot = (idx as u64 * 123_456_789 + 42) % dreggference_wire::col_dispute::dispute58::Q_STREAM;
                }
                *bogus_fine.last_mut().unwrap() = y_val;
                apply_worker_post_fine(&mut st, &encode_u64_le_vec(&bogus_fine), 43_005).unwrap();
                let (_, res_args) = chal
                    .resolve_bad_step_args(&st, case, bad_row, bad_col, c_star)
                    .unwrap();
                apply_resolve_case_b_step(sha256v, &mut st, &res_args, 43_006).unwrap();
                assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
                assert_eq!(st[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
            }
        }
    }

    /// A real GGUF `PTQ1_0` tensor (wide per-column `f16` group scales) transcoded by
    /// [`crate::gguf_import::transcode_tensor`]: the manifest's registered `w_mat_root` must commit
    /// the integer scale `q` the worker multiplies into `Y`, so `ScaleMode::ColMaxNorm7Int` neither
    /// frames an honest worker at `row_t >= 1` nor lets a cheating one escape.
    #[test]
    fn gguf_transcoded_w_root_binds_integer_scales_on_multi_row_court() {
        use crate::gguf_import::{compute_matrix_court_roots, transcode_tensor};
        use dreggference_wire::col_dispute::dispute58::host::build_w_mat_tree_from_ptq1_tiles;

        let (ring_n, dim_k, dim_n, m_rows) = (128usize, 512usize, 128usize, 4usize);
        let params = StreamParams::insecure_test(ring_n);
        let crs = [0x5Au8; 32];
        let layer_idx = 0u64;
        let kb = dim_k / TILE;

        // GGUF rows: column `c` has group scales around `2^(e_c - 15)`, `e_c` in `6..=24` (`~2^18x` range).
        let mut s = 0x6_6F0F_u64;
        let mut next = || {
            s = s.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
            s >> 11
        };
        let mut raw = Vec::with_capacity(dim_n * kb * PTQ1_BLOCK_BYTES);
        for col in 0..dim_n {
            let e_c = 6 + (next() % 19) as u16;
            for bl in 0..kb {
                let mut trits = [0i8; 128];
                for t in &mut trits {
                    *t = (next() % 3) as i8 - 1;
                }
                let d = if (col, bl) == (3, 1) {
                    0
                } else {
                    ((e_c - (next() % 2) as u16) << 10) | (next() % 1024) as u16
                };
                raw.extend_from_slice(&ptq1_0_encode(&trits, d));
            }
        }
        let (tiles, stats) = transcode_tensor(&raw, dim_k, dim_n).unwrap();
        assert_eq!(stats.zero_columns, 0);

        let ptq_worker = Ptq1MatrixWorker::new_with_k(m_rows as u32, dim_k as u32, dim_n as u32)
            .unwrap()
            .with_weight_tiles(tiles.clone())
            .unwrap();
        let srv = StreamReinsPireServer::setup(&params, &crs, layer_idx, &ptq_worker, m_rows).unwrap();
        let h_cols = extract_h_prime_block_ntt(&params, &crs, layer_idx, &srv.weight, 0).unwrap();
        let model = StreamModelCommitments::from_ptq1_and_h_cols(&tiles, dim_k, dim_n, h_cols).unwrap();

        // The `.ptq1` blocks carry `f16(q)`, which `ColMaxNorm7Int` would read as a different integer.
        let (f16_tree, _, f16_blocks) = build_w_mat_tree_from_ptq1_tiles(&tiles, dim_k, dim_n, false).unwrap();
        let q_max_f16 = u16::from_le_bytes([f16_blocks[0][0][26], f16_blocks[0][0][27]]);
        assert_ne!(i16::from_le_bytes([model.w_col_blocks[0][0][26], model.w_col_blocks[0][0][27]]) as u16, q_max_f16);

        // The registrar's roots (import manifest) equal the court model the challenger drives.
        let registered = compute_matrix_court_roots(&tiles, &srv.weight, &params, &crs, layer_idx).unwrap();
        assert_eq!(registered.w_mat_root, model.w_mat_root());
        assert_eq!(registered.h_mat_root, model.h_mat_root());
        assert_ne!(registered.w_mat_root, f16_tree.root());

        // Real 4-row session; honest response decrypts.
        let entropy = SeedSource::FixedForBenchmark(b"gguf-w-root-i16-scale-parity");
        let session = StreamSession::new(&params, &crs, m_rows, &entropy).unwrap();
        let sketch = srv.build_direct_sketch().unwrap();
        let amp = srv.layer.public.x_abs_max().clamp(1, 3);
        let x: Vec<i8> = (0..m_rows * dim_k).map(|i| (((i as i64 * 29 + 5) % (2 * amp + 1)) - amp) as i8).collect();
        let (query, pending) = session.encrypt(&srv.layer.public, &x).unwrap();
        let prestaged = srv.prestage(session.upload()).unwrap();
        let (honest_resp, honest_scan) = srv.respond(&query, &prestaged).unwrap();
        session
            .verify_and_decrypt(pending, &srv.layer.public, &honest_resp, &srv.mask_public, &sketch)
            .expect("honest response decrypts");

        let worker_sk = SigningKey::from_bytes(&[0x71; 32]);
        let receipt = |resp: &StreamResponse, y: &[u64]| {
            produce_signed_stream_receipt([0xC6; 32], 1, 0, 1, 10_002, 5_000, &query, session.upload(), resp, y, &worker_sk, &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk))
                .unwrap()
        };
        let open = |signed: &SignedStreamReceipt, chal: &StreamDisputeChallenger, row_t: usize, col_j: usize, slot: u64| {
            let (b_val, b_path) = chal.open_b_star(row_t, col_j);
            verify_b_star_opening(sha256v, &signed.receipt.b_star_root, m_rows as u32, dim_n as u32, row_t as u32, col_j as u32, b_val, &b_path)
                .unwrap();
            let mut st = vec![0u8; DISPUTE58_STATE_LEN];
            let p = OpenDisputeParams {
                bump: 255,
                scale_mode: ScaleMode::ColMaxNorm7Int,
                scale_shift_s: 0,
                receipt_digest: signed.digest(),
                worker: signed.receipt.worker,
                challenger: [0x22; 32],
                source_record: [0u8; 32],
                w_matrix_root: registered.w_mat_root,
                h_matrix_root: registered.h_mat_root,
                query_root: signed.receipt.query_root,
                ksk_root: signed.receipt.ksk_root,
                y_root: signed.receipt.y_root,
                b_star_root: signed.receipt.b_star_root,
                m_rows: m_rows as u32,
                dim_k: dim_k as u32,
                dim_n: dim_n as u32,
                case_a_len: registered.case_a_len,
            };
            init_dispute_state(&mut st, &p, Some((row_t as u32, col_j as u32, b_val)), slot).unwrap();
            st
        };

        let (honest_signed, honest_defense) = receipt(&honest_resp, honest_scan.y());
        let honest_chal = StreamDisputeChallenger::new(&model, &query, session.upload(), &honest_resp).unwrap();
        assert_eq!(honest_chal.locate_bad_cell(), None);
        let (row_t, col_j) = (2usize, 7usize);

        // Framing attempt: the f16-byte column decodes to a different Y, but no longer opens
        // against the registered root.
        {
            let f16_dots = honest_defense
                .case_b_dots(row_t, &f16_blocks[col_j], ScaleMode::ColMaxNorm7Int, 0)
                .unwrap();
            let honest_dots = honest_defense
                .case_b_dots(row_t, &model.w_col_blocks[col_j], ScaleMode::ColMaxNorm7Int, 0)
                .unwrap();
            assert_ne!(f16_dots, honest_dots);
            let mut st = open(&honest_signed, &honest_chal, row_t, col_j, 1_000);
            let (_, y_args) = honest_defense.open_y_args(row_t, col_j).unwrap();
            apply_worker_open_y(sha256v, &mut st, &y_args, 1_001).unwrap();
            let f16_col = build_w_mat_tree_from_ptq1_tiles(&tiles, dim_k, dim_n, false).unwrap().1;
            let mut sel = vec![CaseKind::CaseBMatmul as u8];
            sel.extend_from_slice(&f16_col[col_j].root());
            sel.extend_from_slice(&f16_tree.prove_bytes(col_j));
            assert_eq!(apply_select_case(sha256v, &mut st, &sel, 1_002), Err(Dispute58Error::InvalidColumnRootProof));
        }

        // Honest worker at row 2: every step of both cases matches the registered commitments.
        for forced in [CaseKind::CaseBMatmul, CaseKind::CaseAPacking] {
            let mut st = open(&honest_signed, &honest_chal, row_t, col_j, 2_000);
            let (y_val, y_args) = honest_defense.open_y_args(row_t, col_j).unwrap();
            apply_worker_open_y(sha256v, &mut st, &y_args, 2_001).unwrap();
            let (case, sel) = honest_chal.select_case_args(row_t, col_j, y_val, Some(forced)).unwrap();
            apply_select_case(sha256v, &mut st, &sel, 2_002).unwrap();
            let dots = match case {
                CaseKind::CaseBMatmul => honest_defense
                    .case_b_dots(row_t, &model.w_col_blocks[col_j], model.scale_mode, model.scale_shift_s)
                    .unwrap(),
                _ => honest_defense.case_a_dots(row_t, &model.h_cols[col_j]).unwrap(),
            };
            let (prefix, _, coarse) = StreamWorkerDefense::post_coarse_args(&dots);
            apply_worker_post_coarse(&mut st, &coarse, 2_003).unwrap();
            assert_eq!(st[off::STATUS], Dispute58Status::WaitingPickChunk as u8);
            let chunks = dots.len().div_ceil(FINE_STEPS);
            for c_star in 0..chunks {
                let mut sc = st.clone();
                apply_challenger_pick_chunk(&mut sc, &(c_star as u32).to_le_bytes(), 2_004).unwrap();
                let (fine, fine_args) = StreamWorkerDefense::post_fine_args(&prefix, dots.len(), c_star);
                apply_worker_post_fine(&mut sc, &fine_args, 2_005).unwrap();
                for s_local in 0..fine.len() {
                    let args = honest_chal.resolve_step_args_at(case, row_t, col_j, c_star, s_local).unwrap();
                    let r = match case {
                        CaseKind::CaseBMatmul => apply_resolve_case_b_step(sha256v, &mut sc, &args, 2_006),
                        _ => apply_resolve_case_a_step(sha256v, &mut sc, &args, 2_006),
                    };
                    assert_eq!(r, Err(Dispute58Error::StepMatchesHonest), "{case:?} chunk {c_star} step {s_local}");
                }
            }
        }

        // Cheating worker at row 2 (`Y + 1`, hidden at step 13) is convicted in Case B.
        {
            let mut bad_y = honest_scan.y().to_vec();
            let mut bad_resp = honest_resp.clone();
            let cell = row_t * dim_n + col_j;
            bad_y[cell] = addq58(bad_y[cell], 1);
            bad_resp.b_star[cell] = addq58(bad_resp.b_star[cell], 1);
            let (bad_signed, bad_defense) = receipt(&bad_resp, &bad_y);
            let chal = StreamDisputeChallenger::new(&model, &query, session.upload(), &bad_resp).unwrap();
            assert_eq!(chal.locate_bad_cell(), Some((row_t, col_j)));
            let mut st = open(&bad_signed, &chal, row_t, col_j, 3_000);
            let (y_val, y_args) = bad_defense.open_y_args(row_t, col_j).unwrap();
            apply_worker_open_y(sha256v, &mut st, &y_args, 3_001).unwrap();
            let (case, sel) = chal.select_case_args(row_t, col_j, y_val, None).unwrap();
            assert_eq!(case, CaseKind::CaseBMatmul);
            apply_select_case(sha256v, &mut st, &sel, 3_002).unwrap();
            let mut fake = bad_defense
                .case_b_dots(row_t, &model.w_col_blocks[col_j], model.scale_mode, model.scale_shift_s)
                .unwrap();
            fake[13] = addq58(fake[13], 1);
            let (prefix, _, coarse) = StreamWorkerDefense::post_coarse_args(&fake);
            apply_worker_post_coarse(&mut st, &coarse, 3_003).unwrap();
            let (c_star, pick) = chal.pick_bad_chunk_args(&st, case, row_t, col_j).unwrap();
            apply_challenger_pick_chunk(&mut st, &pick, 3_004).unwrap();
            let (_, fine_args) = StreamWorkerDefense::post_fine_args(&prefix, fake.len(), c_star);
            apply_worker_post_fine(&mut st, &fine_args, 3_005).unwrap();
            let (s_local, res) = chal.resolve_bad_step_args(&st, case, row_t, col_j, c_star).unwrap();
            assert_eq!(c_star * FINE_STEPS + s_local, 13);
            apply_resolve_case_b_step(sha256v, &mut st, &res, 3_006).unwrap();
            assert_eq!(st[off::STATUS], Dispute58Status::SlashWorker as u8);
            assert_eq!(st[off::FAULT_KIND], FaultKind::CaseBStepFault as u8);
        }
    }

    fn signed_case_fixture() -> (
        SigningKey,
        StreamModelCommitments,
        PendingDispute58Evidence,
        StreamReceiptExpectation,
    ) {
        let client_sk = SigningKey::from_bytes(&[0x41; 32]);
        let worker_sk = SigningKey::from_bytes(&[0x52; 32]);
        let params = StreamParams::insecure_test(128);
        let crs = [0x24u8; 32];
        let ptq_worker = make_real_ptq1_worker(256, 256, 0xA11CE_5801);
        let srv = StreamReinsPireServer::setup(&params, &crs, 3, &ptq_worker, 2).unwrap();
        let h_cols =
            StreamModelCommitments::extract_all_h_prime_rows_ntt(&params, &crs, 3, &srv.weight)
                .unwrap();
        assert_eq!(h_cols.len(), 256, "multi-block H'_W extraction (2 blocks of n=128)");
        let model_commits = StreamModelCommitments::from_ptq1_and_h_cols(
            ptq_worker.weight_tiles(),
            256,
            256,
            h_cols,
        )
        .unwrap();

        let session = StreamSession::new(
            &params,
            &crs,
            2,
            &SeedSource::FixedForBenchmark(b"wire-roundtrip-d58"),
        )
        .unwrap();
        let x = vec![1i8; 2 * 256];
        let (query, _pending) = session.encrypt(&srv.layer.public, &x).unwrap();
        let pre = srv.prestage(session.upload()).unwrap();
        let (mut resp, scan) = srv.respond(&query, &pre).unwrap();
        let mut bad_y = scan.y().to_vec();
        bad_y[256 + 139] = addq58(bad_y[256 + 139], 5); // row 1, col 139 (second ring block!)
        resp.b_star[256 + 139] = addq58(resp.b_star[256 + 139], 5);

        let qauth = SignedStreamQueryAuth::sign(
            [0xB1; 32],
            7,
            &query,
            session.upload(),
            5_000,
            1_250,
            &client_sk,
        )
        .unwrap();
        assert_eq!(
            SignedStreamQueryAuth::from_bytes(&qauth.to_bytes()),
            Some(qauth)
        );

        let (signed, defense) = produce_signed_stream_receipt(
            [0xB1; 32],
            9,
            4,
            7,
            5_003,
            1_250,
            &query,
            session.upload(),
            &resp,
            &bad_y,
            &worker_sk,
            &crate::receipt_pq::ReceiptPqKey::from_ed25519(&worker_sk),
        )
        .unwrap();
        assert_eq!(
            SignedStreamReceipt::from_bytes(&signed.to_bytes()),
            Some(signed)
        );

        let ev = PendingDispute58Evidence {
            weight_name: "blk.1.test.weight".into(),
            layer_id: 3,
            model_id: 9,
            matrix_idx: 4,
            query_index: 7,
            sk_reads_at_capture: 0,
            reject_reason: Some(StreamReject::Direct),
            auth: qauth,
            receipt: signed,
            query,
            ksk_upload: session.upload().to_vec(),
            response: resp,
            worker_defense: Some(defense),
        };
        let expected = StreamReceiptExpectation {
            worker: worker_sk.verifying_key().to_bytes(),
            model_id: 9,
            matrix_idx: 4,
            m_rows: 2,
        };
        ev.verify_admissibility(&expected, 5_005, 10).unwrap();
        (worker_sk, model_commits, ev, expected)
    }

    #[test]
    fn qauth_and_stream_receipt_wire_roundtrip_and_court_processor_role_gates() {
        let (worker_sk, model_commits, ev, expected) = signed_case_fixture();
        let stranger = SigningKey::from_bytes(&[0x53; 32]);
        let mut wrong_worker = ev.clone();
        wrong_worker.receipt.receipt.worker = stranger.verifying_key().to_bytes();
        wrong_worker.receipt = SignedStreamReceipt::sign(wrong_worker.receipt.receipt, &stranger);
        assert!(wrong_worker
            .verify_admissibility(&expected, 5_005, 10)
            .expect_err("wrong worker must fail expectation admission")
            .contains("independent expectation"));
        for field in 0..3 {
            let mut wrong = ev.clone();
            match field {
                0 => wrong.receipt.receipt.model_id += 1,
                1 => wrong.receipt.receipt.matrix_idx += 1,
                _ => wrong.receipt.receipt.m_rows = 1,
            }
            // Keep each negative receipt cryptographically valid: admission must fail on the
            // independent expectation, not on the re-signed body.
            wrong.receipt = SignedStreamReceipt::sign(wrong.receipt.receipt, &worker_sk);
            let err = wrong
                .verify_admissibility(&expected, 5_005, 10)
                .expect_err("wrong model/matrix/rows must not be admitted");
            assert!(err.contains("independent expectation"), "unexpected error: {err}");
        }

        let chal = ev.challenger(&model_commits).unwrap();
        assert_eq!(chal.locate_bad_cell(), Some((1, 139)));
        let outcome = chal
            .drive_dispute58_court(
                &ev,
                &expected,
                Address::new_from_array([0xDD; 32]),
                Address::new_from_array([0xEE; 32]),
                Address::new_from_array([0x22; 32]),
                5_010,
                5_005,
                10,
                WorkerCourtStrategy::BestDefense { lie_step: 13 },
                None,
                None,
            )
            .unwrap();
        assert_eq!(outcome.verdict, Verdict::SlashWorker);
        assert_eq!(outcome.case_kind, CaseKind::CaseBMatmul);
        assert_eq!(outcome.fault_kind, FaultKind::CaseBStepFault);
        assert_eq!((outcome.row_t, outcome.col_j), (1, 139));
        assert_eq!(outcome.resolved_step_global, Some(13));
        assert!(outcome.max_tx_bytes <= DISPUTE58_LEGACY_TX_MTU);
        assert_eq!(&outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);

        // Negative checks on Dispute58CourtProcessor: worker-sig gate, role-signer gate & tombstone!
        let court_id = Address::new_from_array([0xDD; 32]);
        let challenger = Address::new_from_array([0x22; 32]);
        let worker_addr = Address::new_from_array(ev.receipt.receipt.worker);
        let (b_val, b_path) = chal.open_b_star(1, 139);
        let open_args = D58OpenDisputeArgs {
            scale_mode: model_commits.scale_mode,
            scale_shift_s: model_commits.scale_shift_s,
            receipt_digest: ev.receipt.digest(),
            worker: worker_addr,
            w_matrix_root: model_commits.w_mat_root(),
            h_matrix_root: model_commits.h_mat_root(),
            query_root: ev.receipt.receipt.query_root,
            ksk_root: ev.receipt.receipt.ksk_root,
            y_root: ev.receipt.receipt.y_root,
            b_star_root: ev.receipt.receipt.b_star_root,
            m_rows: 2,
            dim_k: 256,
            dim_n: 256,
            case_a_len: model_commits.case_a_len as u32,
            row_t: 1,
            col_j: 139,
            b_star_val: b_val,
            b_star_path: b_path,
        };
        let (pda, _) = d58_standalone_pda(&court_id, &open_args);
        let open_ix = ix_d58_open_dispute(&court_id, &challenger, &open_args);
        let open_sig = worker_sk
            .sign(&d58_open_statement_message(&court_id, &open_args))
            .to_bytes();
        let ed_ix = ix_d58_open_statement_sig(&court_id, &open_args, &open_sig, 1);

        let mut proc = Dispute58CourtProcessor::new(court_id, 5_010);
        // Bare unsigned standalone OPEN_DISPUTE MUST fail!
        assert_eq!(
            proc.execute(&open_ix, &challenger),
            Err(Dispute58Error::MissingWorkerSignature)
        );
        // Tampering y_root or scale_mode against valid worker signature MUST fail!
        let mut bad_y_args = open_args.clone();
        bad_y_args.y_root[0] ^= 1;
        let bad_y_ix = ix_d58_open_dispute(&court_id, &challenger, &bad_y_args);
        assert_eq!(
            proc.execute_standalone_open(&ed_ix, &bad_y_ix, &challenger),
            Err(Dispute58Error::MissingWorkerSignature)
        );
        let mut bad_scale_args = open_args.clone();
        bad_scale_args.scale_mode = ScaleMode::F16Scaled;
        let bad_scale_ix = ix_d58_open_dispute(&court_id, &challenger, &bad_scale_args);
        assert_eq!(
            proc.execute_standalone_open(&ed_ix, &bad_scale_ix, &challenger),
            Err(Dispute58Error::MissingWorkerSignature)
        );
        // Self-challenge (worker == challenger) MUST fail even with valid sig!
        assert!(proc
            .execute_standalone_open(&ed_ix, &open_ix, &worker_addr)
            .is_err());
        proc.execute_standalone_open(&ed_ix, &open_ix, &challenger)
            .unwrap();

        // Challenger impersonating worker on OP_WORKER_OPEN_Y MUST fail!
        let (y_val, open_y_raw) = ev.worker_defense.as_ref().unwrap().open_y_args(1, 139).unwrap();
        let forged_open_y = ix_d58_worker_open_y(&court_id, &pda, &challenger, y_val, &open_y_raw[8..]);
        assert_eq!(
            proc.execute(&forged_open_y, &challenger),
            Err(Dispute58Error::InvalidState)
        );
        // Timeout -> SlashWorker -> CLOSE_DISPUTE -> attempting to reopen MUST fail permanently!
        proc.advance_slot(WORKER_ROUND_TIMEOUT_SLOTS + 1);
        let to_ix = ix_d58_claim_timeout(&court_id, &pda, &challenger);
        proc.execute(&to_ix, &challenger).unwrap();
        let close_ix = ix_d58_close_dispute(&court_id, &pda, &challenger, &worker_addr, None);
        proc.execute(&close_ix, &challenger).unwrap();
        assert_eq!(
            proc.execute_standalone_open(&ed_ix, &open_ix, &challenger),
            Err(Dispute58Error::InvalidState)
        );
    }

    #[test]
    fn packed_multi_row_standalone_dispute58_case_a_case_b_and_honest_exoneration() {
        use crate::worker_ed448::{WorkerEd448Signer, WorkerQueryAuth, WorkerStreamReceipt};
        use dark_pouw::stream_reinspire::{default_packed_block_cols, PackedStreamServerLayer};
        use dregg_id::ed448::Ed448SigningKey;

        let params = StreamParams::insecure_test(128);
        let crs = [0x5Au8; 32];
        let layer_idx = 2u64;
        let packed_rows = 4usize;
        let dim_k = 256usize;
        let dim_n = 256usize;
        let block_cols = default_packed_block_cols(params.n, dim_k, packed_rows).unwrap();
        let ptq_worker = make_real_ptq1_worker(dim_k, dim_n, 0x7711_55AA);
        let iw = ptq_worker.to_int_weight("packed-d58-test").unwrap();

        let (packed_server, _mask_pub) = PackedStreamServerLayer::setup(
            &params,
            &crs,
            layer_idx,
            &iw,
            packed_rows,
            block_cols,
        )
        .unwrap();
        let model = PackedModelCommitments::from_ptq1_packed(
            ptq_worker.weight_tiles(),
            dim_k,
            dim_n,
            &iw,
            &params,
            &crs,
            layer_idx,
            packed_rows,
            block_cols,
        )
        .unwrap();
        assert_eq!(model.h_mat_roots().len(), packed_rows);

        let worker_ed25519 = SigningKey::from_bytes(&[0x33; 32]);
        let worker_ed448 = Ed448SigningKey::from_seed([0x44; 57]);
        let client_ed448 = Ed448SigningKey::from_seed([0x55; 57]);
        let pq_root = [0x66; 32];
        let epoch = 9u64;
        let court_id = Address::new_from_array([0xDD; 32]);
        let challenger = Address::new_from_array([0x22; 32]);
        let channel = [0xC1; 32];

        let session = StreamSession::new_single(
            &params,
            &crs,
            &SeedSource::FixedForBenchmark(b"packed-d58-session"),
        )
        .unwrap();
        let upload_ksk = session.upload()[0].clone();
        let x: Vec<i16> = (0..packed_rows * dim_k)
            .map(|i| ((i % 7) as i16) - 3)
            .collect();
        let (query, _pending) = session
            .query_packed_rows_i16(&packed_server.public, &x, packed_rows)
            .unwrap();
        let pre = packed_server.prestage_mask(&iw, &upload_ksk).unwrap();
        let (honest_resp, honest_scan) = packed_server
            .apply_prestaged_scan(&iw, &query, &pre)
            .unwrap();

        let build_ev = |seq: u64, resp: PackedStreamResponse, y_all: Vec<u64>| {
            let mut signer = WorkerEd448Signer::new(worker_ed448.clone(), epoch, pq_root);
            let q_root = query.dispute58_query_root().unwrap();
            let k_root = ksk_upload_dispute58_root(std::slice::from_ref(&upload_ksk)).unwrap();
            let qauth = WorkerQueryAuth::sign(channel, seq, q_root, k_root, 1_000, 250, &client_ed448);
            let y_batch_root = build_y58_tree(&y_all).unwrap().root();
            let b_batch_root = resp.dispute58_b_star_root().unwrap();
            let rc_unsigned = WorkerStreamReceipt {
                channel,
                worker: signer.verifying_key(),
                model_id: 7,
                matrix_idx: layer_idx as u32,
                m_rows: packed_rows as u32,
                seq,
                issued_slot: 1_002,
                query_root: q_root,
                ksk_root: k_root,
                y_root: y_batch_root,
                b_star_root: b_batch_root,
                fee: 250,
                signature: Ed448Signature([0u8; ED448_SIGNATURE_LEN]),
                pq: dreggference_wire::pq_receipt::PqAttestation::UNSIGNED,
            };
            let (worker_receipt, commit_sig, commitment_pq) =
                signer.sign_receipt_and_commitment(rc_unsigned).unwrap();
            let (per_row_y_roots, per_row_d58_open_sigs, defenses) =
                produce_packed_row_d58_sigs_and_defenses(
                    &court_id,
                    model.scale_mode,
                    model.scale_shift_s,
                    &worker_receipt.digest(),
                    &model.w_mat_root(),
                    &model.h_mat_roots(),
                    model.case_a_len as u32,
                    &query,
                    &upload_ksk,
                    &resp,
                    &y_all,
                    &worker_ed25519.verifying_key().to_bytes(),
                    |court, bodies| {
                        crate::worker_signer::sign_packed_row_opens_with(&worker_ed25519, court, bodies)
                            .map_err(|e| e.to_string())
                    },
                )
                .unwrap();
            PendingPackedDispute58Evidence {
                weight_name: "blk.2.packed.weight".into(),
                layer_id: layer_idx,
                model_id: 7,
                matrix_idx: layer_idx as u32,
                query_index: seq as usize,
                sk_reads_at_capture: 0,
                reject_reason: Some(StreamReject::Direct),
                court_id,
                worker_ed25519: worker_ed25519.verifying_key().to_bytes(),
                qauth,
                worker_receipt,
                ed448_commitment_sig: commit_sig.0,
                ed448_commitment_pq: commitment_pq,
                ed448_epoch: epoch,
                ed448_pq_root: pq_root,
                query: query.clone(),
                upload_ksk: upload_ksk.clone(),
                response: resp,
                per_row_y_roots,
                per_row_d58_open_sigs,
                per_row_worker_defense: Some(defenses),
            }
        };

        let expected = Ed448StreamReceiptExpectation {
            worker: worker_ed448.verifying_key(),
            model_id: 7,
            matrix_idx: layer_idx as u32,
            m_rows: packed_rows as u32,
        };
        let expected_worker_ed25519 = worker_ed25519.verifying_key().to_bytes();

        // 1. Case B (matmul lie) on packed row slot 3, col 139 (second ring block!)
        let mut resp_b = honest_resp.clone();
        let mut y_b = honest_scan.y().to_vec();
        let bad_idx = 3 * dim_n + 139;
        y_b[bad_idx] = addq58(y_b[bad_idx], 17);
        resp_b.b_star[bad_idx] = addq58(resp_b.b_star[bad_idx], 17);
        let ev_b = build_ev(1, resp_b, y_b);
        let chal_b = ev_b.challenger(&model).unwrap();
        assert_eq!(chal_b.locate_bad_cell(), Some((3, 139)));
        let mut wrong_expected = expected;
        wrong_expected.worker = Ed448SigningKey::from_seed([0x99; 57]).verifying_key();
        assert!(ev_b
            .verify_admissibility(&model, &wrong_expected, &expected_worker_ed25519, 1_003, 16)
            .is_err());
        assert!(ev_b
            .verify_admissibility(&model, &expected, &[0x99; 32], 1_003, 16)
            .is_err());
        let out_b = chal_b
            .drive_standalone_dispute58(
                &ev_b,
                &expected,
                &expected_worker_ed25519,
                challenger,
                1_010,
                1_003,
                16,
                WorkerCourtStrategy::BestDefense { lie_step: 9 },
                None,
                None,
            )
            .unwrap();
        assert_eq!((out_b.row_slot, out_b.col_j), (3, 139));
        assert!(
            out_b.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES,
            "standalone DRGD58OP1 proof {} B must be <= {} B",
            out_b.standalone_proof.legacy_tx_bytes,
            DISPUTE58_STANDALONE_PROOF_MAX_BYTES
        );
        assert!(out_b.ed448_verification.cursor_steps > 0);
        assert_eq!(out_b.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(out_b.court_outcome.case_kind, CaseKind::CaseBMatmul);
        assert_eq!(out_b.court_outcome.fault_kind, FaultKind::CaseBStepFault);
        assert_eq!(&out_b.court_outcome.tombstone[..8], &DISPUTE58_CLOSED_MAGIC);

        // 2. Case A (packing lie with honest Y!) on packed row slot 2, col 201!
        let mut resp_a = honest_resp.clone();
        let bad_idx_a = 2 * dim_n + 201;
        resp_a.b_star[bad_idx_a] = addq58(resp_a.b_star[bad_idx_a], 1);
        let ev_a = build_ev(2, resp_a, honest_scan.y().to_vec());
        let chal_a = ev_a.challenger(&model).unwrap();
        assert_eq!(chal_a.locate_bad_cell(), Some((2, 201)));
        let out_a = chal_a
            .drive_standalone_dispute58(
                &ev_a,
                &expected,
                &expected_worker_ed25519,
                challenger,
                1_020,
                1_003,
                16,
                WorkerCourtStrategy::BestDefense { lie_step: 21 },
                None,
                None,
            )
            .unwrap();
        assert_eq!((out_a.row_slot, out_a.col_j), (2, 201));
        assert!(out_a.standalone_proof.legacy_tx_bytes <= DISPUTE58_STANDALONE_PROOF_MAX_BYTES);
        assert_eq!(out_a.court_outcome.verdict, Verdict::SlashWorker);
        assert_eq!(out_a.court_outcome.case_kind, CaseKind::CaseAPacking);
        assert_eq!(out_a.court_outcome.fault_kind, FaultKind::CaseAStepFault);

        // 3. Honest worker exoneration across BOTH Case A and Case B on non-zero row slot 3!
        let ev_h = build_ev(3, honest_resp, honest_scan.y().to_vec());
        let chal_h = ev_h.challenger(&model).unwrap();
        assert_eq!(chal_h.locate_bad_cell(), None);
        for force in [CaseKind::CaseBMatmul, CaseKind::CaseAPacking] {
            let out_h = chal_h
                .drive_standalone_dispute58(
                    &ev_h,
                    &expected,
                    &expected_worker_ed25519,
                    challenger,
                    1_030,
                    1_003,
                    16,
                    WorkerCourtStrategy::BestDefense { lie_step: 0 },
                    Some((3, 139)),
                    Some(force),
                )
                .unwrap();
            assert_eq!(out_h.court_outcome.verdict, Verdict::ExonerateWorker);
        }
    }

    #[test]
    fn bsgs_single_root_case_a_dispute58_zero_extra_path_bytes_slash_and_exonerate() {
        use dark_pouw::stream_reinspire::{BsgsSubringConfig, BsgsSubringServerLayer, BsgsSubringSession};
        use dark_pouw::xof::SeedSource;

        let dim_k = 128usize;
        let dim_n = 128usize;
        let cfg = BsgsSubringConfig::insecure_test(256, 32, 8, 4).unwrap(); // T = 8 time-slots, 8x4 BSGS
        let crs = [0x5Au8; 32];
        let mut ptq1_tiles = vec![0x55u8; dim_n * 29];
        ptq1_tiles[dim_n * 28..].fill(1u8);
        let ptq_worker = crate::inference::Ptq1MatrixWorker::new_with_k(4, dim_k as u32, dim_n as u32)
            .unwrap()
            .with_weight_tiles(ptq1_tiles.clone())
            .unwrap();
        let iw = ptq_worker.to_int_weight("bsgs-dispute").unwrap();
        let (srv, _mask) = BsgsSubringServerLayer::setup(&cfg, &crs, 7, &iw).unwrap();
        let model = BsgsModelCommitments::from_ptq1_and_server_layer(&ptq1_tiles, &srv).unwrap();

        let session = BsgsSubringSession::new(&cfg, &crs, &SeedSource::OsEntropy).unwrap();
        let prestaged = srv.prestage_ksk(session.ksk()).unwrap();

        // Slice at non-zero row_offset = 4 covering 4 MTP rows (t_abs in 4..8, hitting both
        // non-wrapping and negacyclic wrap-around chunks under ONE single h_mat_root!).
        let active_rows = 4usize;
        let row_offset = 4usize;
        let x: Vec<i8> = (0..active_rows * dim_k)
            .map(|i| (((i * 19 + 3) % 7) as i8) - 3)
            .collect();
        let (query, _pending) = session
            .query_slice(&srv.public, &x, row_offset, active_rows)
            .unwrap();
        let (honest_resp, honest_y) = srv
            .respond_slice_with_scan(&iw, &query, &prestaged)
            .unwrap();

        let chal_honest =
            BsgsStreamDisputeChallenger::new(&model, &query, session.ksk(), &honest_resp).unwrap();
        assert_eq!(chal_honest.locate_bad_cell(), None);

        let drive = |y: &[u64], strategy| {
            chal_honest.drive_case_a_single_root_dispute58(
                [0xA1; 32], [0xB1; 32], [0xC1; 32], y, 2_000, strategy,
                Some((active_rows - 1, dim_n - 1)),
            )
        };
        let mut long = honest_y.clone();
        long.push(0);
        for y in [&[][..], &honest_y[..honest_y.len() - 1], &long[..]] {
            let err = drive(y, WorkerCourtStrategy::BestDefense { lie_step: 0 }).unwrap_err();
            assert!(err.contains("BSGS worker Y length"), "{err}");
        }
        for (strategy, expected) in [
            (WorkerCourtStrategy::WithholdY, FaultKind::WorkerTimeoutY),
            (WorkerCourtStrategy::WithholdCoarse, FaultKind::WorkerTimeoutCoarse),
            (WorkerCourtStrategy::WithholdFine, FaultKind::WorkerTimeoutFine),
        ] {
            let outcome = drive(&honest_y, strategy).unwrap();
            assert_eq!(outcome.verdict, Verdict::SlashWorker);
            assert_eq!(outcome.fault_kind, expected);
            assert_eq!(outcome.s_global, None);
            assert_eq!(outcome.resolve_args_bytes, 0);
        }

        // 1. Honest worker exoneration across non-zero t_abs = 6 (row_offset=4, dr=2) using single H'_0 root.
        let out_honest = chal_honest
            .drive_case_a_single_root_dispute58(
                [0xA1u8; 32],
                [0xB1u8; 32],
                [0xC1u8; 32],
                &honest_y,
                2_000,
                WorkerCourtStrategy::BestDefense { lie_step: 0 },
                Some((2, 13)),
            )
            .unwrap();
        assert_eq!(out_honest.verdict, Verdict::ExonerateWorker);
        assert_eq!(out_honest.h_mat_root, model.h_mat_root());
        assert_eq!(out_honest.t_abs, 6);
        assert_eq!(out_honest.extra_merkle_path_bytes, 0);

        // 2. Case A tamper on t_abs = 5 (dr = 1) at a NON-wrapping step (q_blk = 0 -> 0 + 10 < 16, negated = false)
        //    and at a WRAPPING step (q_blk = 10 -> 10 + 10 >= 16, negated = true)!
        let mut resp_bad = honest_resp.clone();
        let bad_dr = 1usize;
        let bad_col = 19usize;
        let bad_cell = bad_dr * dim_n + bad_col;
        resp_bad.b_star[bad_cell] = addq58(resp_bad.b_star[bad_cell], 1);
        let chal_bad =
            BsgsStreamDisputeChallenger::new(&model, &query, session.ksk(), &resp_bad).unwrap();
        assert_eq!(chal_bad.locate_bad_cell(), Some((bad_dr, bad_col)));

        for (lie_step, expect_negated) in [(0usize, false), (10usize, true)] {
            let out = chal_bad
                .drive_case_a_single_root_dispute58(
                    [0xA2u8; 32],
                    [0xB2u8; 32],
                    [0xC2u8; 32],
                    &honest_y,
                    2_100 + lie_step as u64,
                    WorkerCourtStrategy::BestDefense { lie_step },
                    None,
                )
                .unwrap();
            assert_eq!(out.verdict, Verdict::SlashWorker);
            assert_eq!(out.fault_kind, FaultKind::CaseAStepFault);
            assert_eq!(out.h_mat_root, model.h_mat_root());
            assert_eq!(out.t_abs, row_offset + bad_dr);
            assert_eq!(out.negated, Some(expect_negated));
            assert_eq!(
                out.extra_merkle_path_bytes, 0,
                "single-root 16-chunk-shifted BSGS Case A must add 0 extra Merkle path bytes"
            );
        }
    }
}
