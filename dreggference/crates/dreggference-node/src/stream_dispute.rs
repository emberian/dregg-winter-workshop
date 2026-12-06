// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Production bridge between 58-bit `dark_pouw::stream_reinspire` and the `Dispute58` fraud court:
//! - Client `QAUTH` query/KSK/slot-freshness authentication (`SignedStreamQueryAuth`),
//! - Worker `StreamReceipt` (`DRGCHN/SRCPT/v1`) signing & honest defense (`SignedStreamReceipt`,
//!   `StreamWorkerDefense`),
//! - Watcher/challenger fault localization, Case A / Case B selection, and 2-round `(Coarse, Fine)`
//!   proof generation (`StreamDisputeChallenger`).

use dark_pouw::stream_reinspire::{
    ksk_upload_dispute58_root, ksk_upload_dispute58_tree, KskUpload, ScanRecord, StreamQuery,
    StreamResponse,
};
use dreggference_wire::channel::{
    qauth_message, sha256, stream_attest_message, ManifestProof, OpenBondDisputeArgs, StreamReceipt,
};
use dreggference_wire::col_dispute::dispute58::host::{
    build_b58_tree, build_h_mat_tree, build_prefix_coarse_q58, build_w_mat_tree_from_ptq1_tiles,
    build_y58_tree, encode_u64_le_vec, extract_fine_slice_q58, find_first_bad_coarse_chunk,
    find_first_bad_fine_step, read_onchain_coarse_sums, read_onchain_fine_sums, MerkleTree58,
};
use dreggference_wire::col_dispute::dispute58::{
    addq58, eval_case_a_sub16, eval_case_b_sub16, reduce_q58_i128, CaseKind, ScaleMode, FINE_STEPS,
    PACKED58_SUB16_BYTES, SUB_CHUNK,
};
use dreggference_wire::col_dispute::{PTQ1_BLOCK_BYTES, TILE};
use ed25519_dalek::{Signature, Signer, SigningKey, VerifyingKey};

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
        let msg = qauth_message(&channel, seq, &query_root, &ksk_root, min_slot, fee);
        let client_pubkey = client_sk.verifying_key().to_bytes();
        let signature = client_sk.sign(&msg).to_bytes();
        Ok(Self {
            channel,
            seq,
            query_root,
            ksk_root,
            min_slot,
            fee,
            client_pubkey,
            signature,
        })
    }

    pub fn message(&self) -> [u8; dreggference_wire::channel::QAUTH_MESSAGE_LEN] {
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
}

/// Worker-signed canonical 58-bit `StreamReceipt` (`DRGCHN/SATTS/v1 || digest(DRGCHN/SRCPT/v1 || encode)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedStreamReceipt {
    pub receipt: StreamReceipt,
    pub worker_sig: [u8; 64],
}

impl SignedStreamReceipt {
    pub fn sign(receipt: StreamReceipt, worker_sk: &SigningKey) -> Self {
        let msg = stream_attest_message(&receipt.digest(sha256));
        let worker_sig = worker_sk.sign(&msg).to_bytes();
        Self {
            receipt,
            worker_sig,
        }
    }

    pub fn digest(&self) -> [u8; 32] {
        self.receipt.digest(sha256)
    }

    pub fn verify_worker_sig(&self) -> bool {
        let Ok(vk) = VerifyingKey::from_bytes(&self.receipt.worker) else {
            return false;
        };
        let msg = stream_attest_message(&self.digest());
        vk.verify_strict(&msg, &Signature::from_bytes(&self.worker_sig))
            .is_ok()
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
        if self.receipt.channel != auth.channel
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
) -> Result<(SignedStreamReceipt, StreamWorkerDefense), String> {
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
        channel,
        worker: worker_sk.verifying_key().to_bytes(),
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
    let signed = SignedStreamReceipt::sign(receipt, worker_sk);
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
        Ok(Self {
            dim_k,
            dim_n,
            case_a_len,
            scale_mode: ScaleMode::ColMaxNorm7Int,
            scale_shift_s: 0,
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
        let (_, coarse) = build_prefix_coarse_q58(&dots);
        coarse.last().copied()
    }

    pub fn honest_packing_cell(&self, row_t: usize, col_j: usize) -> Option<u64> {
        let dots = eval_case_a_column_dots(&self.model.h_cols[col_j], &self.ksk_rows[row_t])?;
        let (_, coarse) = build_prefix_coarse_q58(&dots);
        coarse.last().copied()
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
        let (_, honest_coarse) = build_prefix_coarse_q58(&dots);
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
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::inference::{Ptq1MatrixWorker, StreamReinsPireServer};
    use dark_pouw::stream_reinspire::{
        extract_h_prime_block_ntt, h_col_root, h_matrix_root, StreamParams, StreamSession,
    };
    use dark_pouw::xof::SeedSource;
    use dreggference_sdk::channel::{ix_open_bond_dispute, ix_stream_receipt_sig};
    use dreggference_sdk::dispute58_pda;
    use dreggference_wire::channel::{ed25519_ix_covers, OpenBondDisputeArgsRef};
    use dreggference_wire::col_dispute::dispute58::host::sha256v;
    use dreggference_wire::col_dispute::dispute58::{
        apply_challenger_pick_chunk, apply_claim_timeout, apply_resolve_case_a_step,
        apply_resolve_case_b_step, apply_select_case, apply_worker_open_y,
        apply_worker_post_coarse, apply_worker_post_fine, init_dispute_state, off,
        verify_b_star_opening, Dispute58Error, Dispute58Status, FaultKind, OpenDisputeParams,
        DISPUTE58_STATE_LEN, ROUND_TIMEOUT_SLOTS,
    };
    use dreggference_wire::col_dispute::{ptq1_0_encode, TILE};
    use solana_address::Address;

    fn make_real_ptq1_worker(k: usize, n: usize, seed_init: u64) -> Ptq1MatrixWorker {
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
        let dpw_col_roots: Vec<[u8; 32]> = h_cols.iter().map(|r| h_col_root(r)).collect();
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
            let (expected_pda, bump) = dispute58_pda(&court_id, &worker_addr, &signed.digest());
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
                apply_claim_timeout(&mut st, 40_000 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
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
                apply_claim_timeout(&mut st, 41_002 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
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
                apply_claim_timeout(&mut st, 42_004 + ROUND_TIMEOUT_SLOTS + 1).unwrap();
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
}
