// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Owner-side subprocess inference and public masked PTQ1 matrix execution.
//! The diagnostic echo backend accepts only a salted commitment on the worker path.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use dreggference_wire::keccak::TurboShake256;
use dreggference_wire::outer_lab::outer_lab_statement_digest;
use dreggference_wire::pouw::{node_hash, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
use dreggference_wire::protocol::{JobMode, MAX_INLINE_PAYLOAD};
use sha2::{Digest as Sha2Digest, Sha256};
use thiserror::Error;

use crate::crypto::RESPONSE_ENVELOPE_OVERHEAD;

/// Exact `PTJ1` / `PTC1` parameters matching `dreggference-col-dispute`.
pub const PTJ1_K: usize = 5120;
pub const PTJ1_GROUP: usize = TILE; // 128
pub const PTJ1_GROUPS: usize = PTJ1_K / PTJ1_GROUP; // 40
pub const PTJ1_Q5: i64 = 771_400_770_593;
pub const PTJ1_TILE_BYTES: usize = PTJ1_GROUP * (PTQ1_BLOCK_BYTES + 1); // 3,712 B
pub const PTJ1_ROW_DOMAIN: &[u8] = b"dreggference/Bc-i40/v1";
pub const PTJ1_OUTPUT_DOMAIN: &[u8] = b"dreggference/Yq5/v1";
pub const PTJ1_NODE_DOMAIN: &[u8] = b"dreggference/matrix-node/v1";

#[derive(Debug, Error)]
pub enum InferenceError {
    #[error("blind inference hook: {0}")]
    BlindHook(String),
    #[error("inference backend I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("inference subprocess exited with status {status}: {stderr}")]
    SubprocessFailed { status: i32, stderr: String },
    #[error("missing EagerPqVfhe proof fixture/provider for model {0}")]
    MissingVfheProof(u64),
    #[error("inference output too large for inline Solana payload ({len} > {max})")]
    OutputTooLarge { len: usize, max: usize },
    #[error("invalid PTQ1_0 matrix dimensions: {0}")]
    InvalidMatrixDims(String),
}

/// Request delivered to an [`InferenceBackend`] within its designated trust boundary.
#[derive(Clone, Debug)]
pub struct InferenceRequest {
    pub job_id: u64,
    pub model_id: u64,
    pub mode: JobMode,
    pub prompt: Vec<u8>,
    pub model_ptq1_root: [u8; 32],
}

/// Output produced by an [`InferenceBackend`].
#[derive(Clone, Debug)]
pub struct InferenceOutput {
    pub completion: Vec<u8>,
    pub settled_root: [u8; 32],
    /// Optional `Ring71 + OuterLab` (`OuterLabStatement || raw proof`) bytes when `mode == EagerPqVfhe`.
    pub vfhe_proof_bytes: Option<Vec<u8>>,
    pub matrix: Option<Ptj1ExecutionWitness>,
}

pub trait InferenceBackend: Send + Sync {
    fn matrix_weights(&self) -> Option<&Ptq1MatrixWorker> {
        None
    }

    /// Only explicitly supported operations can be dispatched by an untrusted worker.
    fn public_operation(&self) -> PublicOperation {
        PublicOperation::OwnerOnly
    }

    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError>;
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum PublicOperation {
    OwnerOnly,
    Diagnostic,
    MaskedMatrix,
}

/// Invocation mode for [`SubprocessBridgeBackend`].
#[derive(Clone, Debug)]
pub enum SubprocessMode {
    /// Generic stdio bridge: passes prompt bytes on `stdin` and reads completion from `stdout`.
    Stdio,
    /// Native `llama-dark-pouw` (`llama-completion` / `llama-cli`) bridge: passes
    /// `-m <gguf> -f /dev/stdin -n <max_tokens> -no-cnv --no-display-prompt --log-disable --no-warmup`
    /// and an authenticated local hook deployment with verified tile settlements.
    LlamaDarkPouw {
        max_tokens: u32,
        hook_lib: Option<PathBuf>,
        dpw_scheme: Option<String>,
        dpw_layers: Option<String>,
    },
}

/// Primary production/preview inference bridge invoking `llama-dark-pouw` (`llama-completion`)
/// over real GGUF weights or an external stdio inference runtime.
#[derive(Clone, Debug)]
pub struct SubprocessBridgeBackend {
    pub command: PathBuf,
    pub mode: SubprocessMode,
    pub extra_args: Vec<String>,
    pub model_path: Option<PathBuf>,
    pub vfhe_proof_path: Option<PathBuf>,
    pub extra_env: Vec<(String, String)>,
}

impl SubprocessBridgeBackend {
    pub fn new(command: impl Into<PathBuf>) -> Self {
        Self {
            command: command.into(),
            mode: SubprocessMode::Stdio,
            extra_args: Vec::new(),
            model_path: None,
            vfhe_proof_path: None,
            extra_env: Vec::new(),
        }
    }

    /// Configure a real `llama-dark-pouw` (`llama-completion`) worker backend with optional
    /// `libdark-pouw-hook.so` preload and `DPW_*` parameters.
    pub fn llama_dark_pouw(
        llama_bin: impl Into<PathBuf>,
        model_gguf: impl Into<PathBuf>,
        max_tokens: u32,
    ) -> Self {
        Self {
            command: llama_bin.into(),
            mode: SubprocessMode::LlamaDarkPouw {
                max_tokens,
                hook_lib: None,
                dpw_scheme: None,
                dpw_layers: None,
            },
            extra_args: Vec::new(),
            model_path: Some(model_gguf.into()),
            vfhe_proof_path: None,
            extra_env: Vec::new(),
        }
    }
}

impl InferenceBackend for SubprocessBridgeBackend {
    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError> {
        let mut cmd = Command::new(&self.command);
        if let Some(ref model_path) = self.model_path {
            cmd.arg("-m").arg(model_path);
        }
        let stats_dir = tempfile::tempdir()?;
        let stats_path = stats_dir.path().join("hook.json");
        let use_stdin = match &self.mode {
            SubprocessMode::Stdio => true,
            SubprocessMode::LlamaDarkPouw {
                max_tokens,
                hook_lib,
                dpw_scheme,
                dpw_layers,
            } => {
                cmd.args(["-ngl", "0"]).arg("-f")
                    .arg("/dev/stdin")
                    .arg("-n")
                    .arg(max_tokens.to_string())
                    .arg("-no-cnv")
                    .arg("--no-display-prompt")
                    .arg("--log-disable")
                    .arg("--no-warmup");
                let hook = hook_lib
                    .as_ref()
                    .ok_or_else(|| InferenceError::BlindHook("hook library is required".into()))?;
                if dpw_layers.as_deref().is_some_and(|s| s != "all") {
                    return Err(InferenceError::BlindHook(
                        "all layers must use the hook".into(),
                    ));
                }
                cmd.env("LLAMA_MUL_MAT_HOOK_LIB", hook.canonicalize()?)
                    .env("DPW_SCHEME", dpw_scheme.as_deref().unwrap_or("lpn"))
                    .env("DPW_VERIFY_TILES", "1")
                    .env("DPW_SECURITY", "128")
                    .env("DPW_PAD", "128")
                    .env("DPW_COMBINE", "3pc")
                    .env("DPW_LAYERS", "all")
                    .env("DPW_HEAD", "1")
                    .env("DPW_SETTLE", "1")
                    .env("DPW_STATS", &stats_path);
                true
            }
        };
        cmd.args(&self.extra_args);
        cmd.env("DREGG_JOB_ID", req.job_id.to_string())
            .env("DREGG_MODEL_ID", req.model_id.to_string())
            .env(
                "DREGG_MODE",
                match req.mode {
                    JobMode::Optimistic => "optimistic",
                    JobMode::EagerPqVfhe => "eager-pq-vfhe",
                },
            );
        for (k, v) in &self.extra_env {
            if matches!(self.mode, SubprocessMode::LlamaDarkPouw { .. })
                && (k.starts_with("DPW_") || k == "LLAMA_MUL_MAT_HOOK_LIB")
            {
                return Err(InferenceError::BlindHook("unsafe hook override".into()));
            }
            cmd.env(k, v);
        }

        cmd.env_remove("DPW_SEED");
        if use_stdin {
            cmd.stdin(Stdio::piped());
        } else {
            cmd.stdin(Stdio::null());
        }
        cmd.stdout(Stdio::piped()).stderr(Stdio::piped());

        let mut child = cmd.spawn()?;
        if use_stdin {
            if let Some(mut stdin) = child.stdin.take() {
                stdin.write_all(&req.prompt)?;
            }
        }
        let output = child.wait_with_output()?;
        if !output.status.success() {
            return Err(InferenceError::SubprocessFailed {
                status: output.status.code().unwrap_or(-1),
                stderr: String::from_utf8_lossy(&output.stderr).into_owned(),
            });
        }

        if matches!(self.mode, SubprocessMode::LlamaDarkPouw { .. }) {
            let stats: serde_json::Value = serde_json::from_slice(
                &std::fs::read(&stats_path)
                    .map_err(|e| InferenceError::BlindHook(e.to_string()))?,
            )
            .map_err(|e| InferenceError::BlindHook(e.to_string()))?;
            let calls = stats["calls"].as_u64().unwrap_or(0);
            if calls == 0
                || stats["settlements"].as_u64() != Some(calls)
                || stats["settlement_failures"].as_u64() != Some(0)
                || stats["route_head"] != true
                || stats["security_bits"].as_u64() != Some(128)
                || stats["tile_verifies"].as_u64().unwrap_or(0) == 0
                || stats["tile_failures"].as_u64() != Some(0)
            {
                return Err(InferenceError::BlindHook(
                    "missing or failed masked matrix settlements".into(),
                ));
            }
            eprintln!("Dark-PoUW verified {calls} masked matrix settlements");
        }
        let completion = output.stdout;
        // Bind completion + prompt + model root into a deterministic settled_root digest.
        let mut h = TurboShake256::new(0x54);
        h.absorb(b"dreggference/subprocess-settled/v1")
            .absorb_u64(req.job_id)
            .absorb_u64(req.model_id)
            .absorb(&req.model_ptq1_root)
            .absorb(&req.prompt)
            .absorb(&completion);
        let settled_root = h.digest32();

        let vfhe_proof_bytes = match req.mode {
            JobMode::Optimistic => None,
            JobMode::EagerPqVfhe => {
                let path = self
                    .vfhe_proof_path
                    .as_ref()
                    .ok_or(InferenceError::MissingVfheProof(req.model_id))?;
                Some(std::fs::read(path)?)
            }
        };

        let final_settled_root = match &vfhe_proof_bytes {
            Some(pf) => outer_lab_statement_digest(pf).unwrap_or(settled_root),
            None => settled_root,
        };

        Ok(InferenceOutput {
            matrix: None,
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
        })
    }
}

/// Complete `PTJ1` / `PTC1` single-column execution witness emitted by [`Ptq1MatrixWorker`],
/// byte-exact with `dreggference-col-dispute`.
#[derive(Clone, Debug)]
pub struct Ptj1ExecutionWitness {
    pub weight_root: [u8; 32],
    pub input_root: [u8; 32],
    pub output_root: [u8; 32],
    pub n: u32,
    pub m: u32,
    pub masked_output: Vec<u64>,
    pub row_t: u32,
    pub col_j: u32,
    pub value_q5: u64,
    /// Concatenated `40` `(tile_3712B || merkle_path)` records for `dreggference-col-dispute` opcode 3.
    pub col_tile_proofs: Vec<u8>,
    /// Single-cell resolve payload `row_i40 (25600 B) || claimed_u64 (8 B) || row_path || output_path`
    /// for `dreggference-col-dispute` opcode 4.
    pub resolve_witness: Vec<u8>,
}

/// Real `K = 5120` `PTQ1_0` tiled matrix-multiplication worker emitting byte-exact `PTJ1` / `PTC1`
/// commitments and single-column dispute witnesses (not a conversational LLM).
#[derive(Clone, Debug)]
pub struct Ptq1MatrixWorker {
    /// PTQ1 tiles in row-major (K tile, output-column tile) order.
    weight_tiles: Vec<u8>,
    /// Number of output columns `N` (must be a positive multiple of `128`).
    pub n_cols: u32,
    /// Number of input rows `M` (`>= 1`).
    pub m_rows: u32,
    /// Optional `Ring71 + OuterLab` proof payload for `EagerPqVfhe` mode.
    pub vfhe_proof_fixture: Option<Vec<u8>>,
}

impl Default for Ptq1MatrixWorker {
    fn default() -> Self {
        Self {
            weight_tiles: Vec::new(),
            n_cols: PTJ1_GROUP as u32,
            m_rows: 1,
            vfhe_proof_fixture: None,
        }
    }
}

impl Ptq1MatrixWorker {
    pub fn new(m_rows: u32, n_cols: u32) -> Result<Self, InferenceError> {
        if m_rows == 0 || n_cols == 0 || (n_cols as usize) % PTJ1_GROUP != 0 {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "require m >= 1 and n > 0 multiple of 128, got m={m_rows} n={n_cols}"
            )));
        }
        Ok(Self {
            weight_tiles: Vec::new(),
            n_cols,
            m_rows,
            vfhe_proof_fixture: None,
        })
    }

    pub fn with_weight_tiles(mut self, bytes: Vec<u8>) -> Result<Self, InferenceError> {
        let expected = PTJ1_GROUPS * (self.n_cols as usize / PTJ1_GROUP) * PTJ1_TILE_BYTES;
        if bytes.len() != expected {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "expected {expected} weight bytes"
            )));
        }
        self.weight_tiles = bytes;
        Ok(self)
    }

    fn weight_tree(&self) -> Result<Vec<Vec<[u8; 32]>>, InferenceError> {
        let tile_cols = self.n_cols as usize / PTJ1_GROUP;
        let tiles = self.weight_tiles.chunks_exact(PTJ1_TILE_BYTES);
        if tiles.len() != PTJ1_GROUPS * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let w_leaves: Vec<_> = tiles
            .enumerate()
            .map(|(i, tile)| {
                let (blocks, scales) = tile.split_at(PTJ1_GROUP * PTQ1_BLOCK_BYTES);
                let q: Vec<_> = scales.iter().map(|&v| v as i8).collect();
                ptq1_block_leaf_hash(i / tile_cols, i % tile_cols, blocks, &q)
            })
            .collect();
        Ok(build_merkle_tree(&w_leaves, node_hash))
    }

    /// Admit a model from the locally installed tiles using the same opening checks as a remote registry.
    pub fn verify_registered_weights(
        &self,
        model: &dreggference_wire::protocol::ModelRecord,
        gate: &mut crate::admissibility::ModelAdmissibilityGate,
    ) -> Result<(), crate::admissibility::AdmissibilityError> {
        use crate::admissibility::AdmissibilityError;
        if model.dim_k as usize != PTJ1_K
            || model.dim_r as usize != PTJ1_GROUP
            || model.dim_n != self.n_cols
            || model.dim_m != self.m_rows
        {
            return Err(AdmissibilityError::MalformedOpening);
        }
        let tree = self
            .weight_tree()
            .map_err(|_| AdmissibilityError::MalformedOpening)?;
        if tree.last().and_then(|v| v.first()) != Some(&model.ptq1_merkle_root) {
            return Err(AdmissibilityError::MerkleRootMismatch(model.model_id));
        }
        let width = self.n_cols as usize / PTJ1_GROUP;
        for (i, tile) in self.weight_tiles.chunks_exact(PTJ1_TILE_BYTES).enumerate() {
            let (blocks, scales) = tile.split_at(PTJ1_GROUP * PTQ1_BLOCK_BYTES);
            let path = tree
                .iter()
                .take(tree.len() - 1)
                .enumerate()
                .map(|(depth, level)| level[(i >> depth) ^ 1])
                .collect();
            let opening = dreggference_wire::pouw::Ptq1WeightOpening {
                blocks: blocks.to_vec(),
                q: scales.iter().map(|&v| v as i8).collect(),
                path,
            };
            gate.verify_and_admit_ptq1_block(model, i / width, i % width, &opening)?;
        }
        gate.check_model(model)
    }

    pub fn weight_root(&self) -> Result<[u8; 32], InferenceError> {
        Ok(self
            .weight_tree()?
            .last()
            .expect("nonempty registered tree")[0])
    }

    pub fn with_vfhe_proof(mut self, proof_bytes: Vec<u8>) -> Self {
        self.vfhe_proof_fixture = Some(proof_bytes);
        self
    }

    /// Execute `Y = X * W mod Q5` on caller-supplied masked i40 rows and registered
    /// weight tiles. Return a full
    /// `PTJ1` / `PTC1` witness for `(row_t, col_j)`.
    pub fn execute_ptj1(
        &self,
        req: &InferenceRequest,
        row_t: u32,
        col_j: u32,
    ) -> Result<Ptj1ExecutionWitness, InferenceError> {
        let n = self.n_cols as usize;
        let m = self.m_rows as usize;
        if row_t >= self.m_rows || col_j >= self.n_cols {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "coordinate ({row_t}, {col_j}) out of bounds for {m}x{n}"
            )));
        }
        let tile_cols = n / PTJ1_GROUP;
        let total_tiles = PTJ1_GROUPS * tile_cols;

        let tiles: Vec<_> = self.weight_tiles.chunks_exact(PTJ1_TILE_BYTES).collect();
        if tiles.len() != total_tiles {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let w_levels = self.weight_tree()?;
        let weight_root = w_levels.last().expect("non-empty")[0];

        if weight_root != req.model_ptq1_root {
            return Err(InferenceError::InvalidMatrixDims(
                "weight root differs from registered model".into(),
            ));
        }
        let expected_len = m
            .checked_mul(5 * PTJ1_K)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("input size overflow".into()))?;
        if req.prompt.len() != expected_len {
            return Err(InferenceError::InvalidMatrixDims(
                "expected packed masked signed-i40 matrix rows".into(),
            ));
        }
        let rows_i40: Vec<_> = req.prompt.chunks_exact(5 * PTJ1_K).collect();
        let in_leaves: Vec<_> = rows_i40
            .iter()
            .enumerate()
            .map(|(i, row)| sha256_parts(&[PTJ1_ROW_DOMAIN, &(i as u32).to_le_bytes(), row]))
            .collect();
        let in_levels = build_merkle_tree(&in_leaves, sha256_matrix_node);
        let input_root = in_levels.last().expect("non-empty")[0];

        // 3. Exact PTQ1_0 matrix multiply Y[t, c] = dot(row_t, col_c) mod Q5 and build Yq5 tree.
        let mut out_vals = vec![0u64; m * n];
        let mut col_buf = vec![0u8; PTJ1_GROUPS * (PTQ1_BLOCK_BYTES + 1)];
        for bj in 0..tile_cols {
            for col_in_tile in 0..PTJ1_GROUP {
                let c = bj * PTJ1_GROUP + col_in_tile;
                for bl in 0..PTJ1_GROUPS {
                    let tile = &tiles[bl * tile_cols + bj];
                    let dst_off = bl * (PTQ1_BLOCK_BYTES + 1);
                    let src_off = col_in_tile * PTQ1_BLOCK_BYTES;
                    col_buf[dst_off..dst_off + PTQ1_BLOCK_BYTES]
                        .copy_from_slice(&tile[src_off..src_off + PTQ1_BLOCK_BYTES]);
                    col_buf[dst_off + PTQ1_BLOCK_BYTES] =
                        tile[PTJ1_GROUP * PTQ1_BLOCK_BYTES + col_in_tile];
                }
                for (t, row) in rows_i40.iter().enumerate() {
                    out_vals[t * n + c] = ptj1_dot_q5(row, &col_buf);
                }
            }
        }
        let mut out_leaves = Vec::with_capacity(m * n);
        for t in 0..m {
            for c in 0..n {
                let val = out_vals[t * n + c];
                out_leaves.push(sha256_parts(&[
                    PTJ1_OUTPUT_DOMAIN,
                    &(t as u32).to_le_bytes(),
                    &(c as u32).to_le_bytes(),
                    &val.to_le_bytes(),
                ]));
            }
        }
        let out_levels = build_merkle_tree(&out_leaves, sha256_matrix_node);
        let output_root = out_levels.last().expect("non-empty")[0];

        // 4. Emit PTC1 tile proofs for column col_j and PTJ1 resolve witness for (row_t, col_j).
        let target_bj = (col_j as usize) / PTJ1_GROUP;
        let w_depth = w_levels.len() - 1;
        let mut col_tile_proofs =
            Vec::with_capacity(PTJ1_GROUPS * (PTJ1_TILE_BYTES + 32 * w_depth));
        for bl in 0..PTJ1_GROUPS {
            let idx = bl * tile_cols + target_bj;
            col_tile_proofs.extend_from_slice(&tiles[idx]);
            col_tile_proofs.extend_from_slice(&merkle_path_bytes(&w_levels, idx));
        }

        let value_q5 = out_vals[(row_t as usize) * n + (col_j as usize)];
        let row_path = merkle_path_bytes(&in_levels, row_t as usize);
        let out_path = merkle_path_bytes(&out_levels, (row_t as usize) * n + (col_j as usize));
        let mut resolve_witness =
            Vec::with_capacity(5 * PTJ1_K + 8 + row_path.len() + out_path.len());
        resolve_witness.extend_from_slice(&rows_i40[row_t as usize]);
        resolve_witness.extend_from_slice(&value_q5.to_le_bytes());
        resolve_witness.extend_from_slice(&row_path);
        resolve_witness.extend_from_slice(&out_path);

        Ok(Ptj1ExecutionWitness {
            weight_root,
            input_root,
            output_root,
            n: self.n_cols,
            m: self.m_rows,
            row_t,
            col_j,
            masked_output: out_vals,
            value_q5,
            col_tile_proofs,
            resolve_witness,
        })
    }
}

impl InferenceBackend for Ptq1MatrixWorker {
    fn matrix_weights(&self) -> Option<&Ptq1MatrixWorker> {
        Some(self)
    }

    fn public_operation(&self) -> PublicOperation {
        PublicOperation::MaskedMatrix
    }
    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError> {
        let witness = self.execute_ptj1(req, 0, 0)?;
        let settled_root = node_hash(&witness.weight_root, &witness.output_root);

        let w_hex: String = witness.weight_root[..6]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let in_hex: String = witness.input_root[..6]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();
        let out_hex: String = witness.output_root[..6]
            .iter()
            .map(|b| format!("{b:02x}"))
            .collect();

        let mut completion = format!(
            "ptq1-matrix|model={}|job={}|dims={}x{}x{}|q5_y00={}|w_root={w_hex}|in_root={in_hex}|out_root={out_hex}",
            req.model_id,
            req.job_id,
            witness.m,
            PTJ1_K,
            witness.n,
            witness.value_q5,
        )
        .into_bytes();

        let max_pt = MAX_INLINE_PAYLOAD - RESPONSE_ENVELOPE_OVERHEAD;
        if completion.len() > max_pt {
            completion.truncate(max_pt);
        }

        let vfhe_proof_bytes = match req.mode {
            JobMode::Optimistic => None,
            JobMode::EagerPqVfhe => Some(
                self.vfhe_proof_fixture
                    .clone()
                    .ok_or(InferenceError::MissingVfheProof(req.model_id))?,
            ),
        };
        let final_settled_root = match &vfhe_proof_bytes {
            Some(pf) => outer_lab_statement_digest(pf).unwrap_or(settled_root),
            None => settled_root,
        };

        Ok(InferenceOutput {
            matrix: Some(witness),
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
        })
    }
}

/// Deterministic **non-LLM protocol test harness** (`--backend mock-echo --allow-mock-echo`).
///
/// Strictly for CI, `LiteSVM`, and localnet protocol wiring tests. Does NOT perform neural
/// language model inference and MUST NEVER be presented as a production inference engine.
#[derive(Clone, Debug, Default)]
pub struct MockEchoWorker {
    /// Optional `Ring71 + OuterLab` proof fixture (e.g. `ring71_outer_lab_r1.bin`) used in
    /// protocol tests for the stateful on-chain `EagerPqVfhe` verifier primitive.
    pub vfhe_proof_fixture: Option<Vec<u8>>,
    /// Worker identifier included in the synthetic echo payload.
    pub worker_label: String,
}

impl MockEchoWorker {
    pub fn new(worker_label: impl Into<String>) -> Self {
        Self {
            vfhe_proof_fixture: None,
            worker_label: worker_label.into(),
        }
    }

    pub fn with_vfhe_proof(mut self, proof_bytes: Vec<u8>) -> Self {
        self.vfhe_proof_fixture = Some(proof_bytes);
        self
    }

    fn synthetic_digest(model_id: u64, model_root: &[u8; 32], prompt: &[u8]) -> [u8; 32] {
        let mut h = TurboShake256::new(0x53);
        h.absorb(b"dreggference/mock-echo-harness/v1")
            .absorb_u64(model_id)
            .absorb(model_root)
            .absorb(prompt);
        h.digest32()
    }
}

impl InferenceBackend for MockEchoWorker {
    fn public_operation(&self) -> PublicOperation {
        PublicOperation::Diagnostic
    }
    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError> {
        let settled_root = Self::synthetic_digest(req.model_id, &req.model_ptq1_root, &req.prompt);

        let prompt_preview = String::from_utf8_lossy(&req.prompt);
        let short_prompt: String = prompt_preview.chars().take(120).collect();
        let label = if self.worker_label.is_empty() {
            "mock-echo"
        } else {
            &self.worker_label
        };

        let mut completion = format!(
            "[mock-echo:{label} model={} job={}] echo: \"{short_prompt}\"",
            req.model_id, req.job_id
        )
        .into_bytes();

        let max_pt = MAX_INLINE_PAYLOAD - RESPONSE_ENVELOPE_OVERHEAD;
        if completion.len() > max_pt {
            completion.truncate(max_pt);
        }

        let vfhe_proof_bytes = match req.mode {
            JobMode::Optimistic => None,
            JobMode::EagerPqVfhe => Some(
                self.vfhe_proof_fixture
                    .clone()
                    .ok_or(InferenceError::MissingVfheProof(req.model_id))?,
            ),
        };

        // In EagerPqVfhe mode, bind settled_root directly to outer_lab_statement_digest(proof)
        // so on-chain VerifyRing71Step enforces cryptographic statement binding.
        let final_settled_root = match &vfhe_proof_bytes {
            Some(pf) => outer_lab_statement_digest(pf).unwrap_or(settled_root),
            None => settled_root,
        };

        Ok(InferenceOutput {
            matrix: None,
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
        })
    }
}

fn sha256_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

fn sha256_matrix_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    sha256_parts(&[PTJ1_NODE_DOMAIN, l, r])
}

fn build_merkle_tree<F>(leaves: &[[u8; 32]], node_fn: F) -> Vec<Vec<[u8; 32]>>
where
    F: Fn(&[u8; 32], &[u8; 32]) -> [u8; 32],
{
    let width = leaves.len().max(1).next_power_of_two();
    let mut level = Vec::with_capacity(width);
    level.extend_from_slice(leaves);
    level.resize(width, [0u8; 32]);
    let mut levels = vec![level];
    while levels.last().expect("non-empty").len() > 1 {
        let prev = levels.last().expect("non-empty");
        let mut next = Vec::with_capacity(prev.len() / 2);
        for pair in prev.chunks_exact(2) {
            next.push(node_fn(&pair[0], &pair[1]));
        }
        levels.push(next);
    }
    levels
}

fn merkle_path_bytes(levels: &[Vec<[u8; 32]>], index: usize) -> Vec<u8> {
    let depth = levels.len().saturating_sub(1);
    let mut out = Vec::with_capacity(depth * 32);
    for (d, level) in levels.iter().take(depth).enumerate() {
        out.extend_from_slice(&level[(index >> d) ^ 1]);
    }
    out
}

#[inline(always)]
fn signed_i40(b: &[u8]) -> i64 {
    (b[0] as i64)
        | ((b[1] as i64) << 8)
        | ((b[2] as i64) << 16)
        | ((b[3] as i64) << 24)
        | ((b[4] as i8 as i64) << 32)
}

#[inline(always)]
fn strip_dot<const WIDTH: usize>(rows: &[u8], packed: &[u8]) -> i64 {
    let mut sum = 0i64;
    for (values, power) in rows.chunks_exact(5 * WIDTH).zip([1u8, 3, 9, 27, 81]) {
        for (b, word) in packed.iter().zip(values.chunks_exact(5)) {
            let digit = b.wrapping_mul(power);
            let trit = ((u16::from(digit) * 3) >> 8) as i64 - 1;
            sum = sum.wrapping_add(trit * signed_i40(word));
        }
    }
    sum
}

/// Exact `PTQ1_0` column inner product modulo `Q5`, matching `dreggference-col-dispute::dot`.
pub fn ptj1_dot_q5(row_i40: &[u8], column_packed: &[u8]) -> u64 {
    let mut total = 0i64;
    for (r, block) in row_i40
        .chunks_exact(5 * PTJ1_GROUP)
        .zip(column_packed.chunks_exact(PTQ1_BLOCK_BYTES + 1))
    {
        let acc = strip_dot::<16>(&r[..400], &block[..16])
            + strip_dot::<8>(&r[400..600], &block[16..24])
            + strip_dot::<2>(&r[600..], &block[24..26]);
        total += acc * i64::from(block[PTQ1_BLOCK_BYTES] as i8);
    }
    total.rem_euclid(PTJ1_Q5) as u64
}

#[cfg(test)]
#[path = "../tests/bonsai_column/mod.rs"]
mod bonsai_column;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn owner_frontend_uses_stdin_and_rejects_missing_settlements() {
        use std::os::unix::fs::PermissionsExt;
        let dir = tempfile::tempdir().unwrap();
        let bin = dir.path().join("bridge");
        std::fs::write(&bin,b"#!/bin/sh\nprintf '%s\\n' \"$@\" > \"$CHECK_ARGS\"\ncat > \"$CHECK_INPUT\"\nprintf 'unverified'\n").unwrap();
        std::fs::set_permissions(&bin, std::fs::Permissions::from_mode(0o700)).unwrap();
        let hook = dir.path().join("hook");
        std::fs::write(&hook, b"test").unwrap();
        let args = dir.path().join("args");
        let input = dir.path().join("input");
        let mut backend =
            SubprocessBridgeBackend::llama_dark_pouw(bin, dir.path().join("model"), 1);
        backend.mode = SubprocessMode::LlamaDarkPouw {
            max_tokens: 1,
            hook_lib: Some(hook),
            dpw_scheme: None,
            dpw_layers: None,
        };
        backend.extra_env = vec![
            ("CHECK_ARGS".into(), args.display().to_string()),
            ("CHECK_INPUT".into(), input.display().to_string()),
        ];
        let req = InferenceRequest {
            job_id: 0,
            model_id: 0,
            mode: JobMode::Optimistic,
            prompt: b"private request bytes".to_vec(),
            model_ptq1_root: [0; 32],
        };
        assert!(matches!(
            backend.infer(&req),
            Err(InferenceError::BlindHook(_))
        ));
        assert_eq!(std::fs::read(input).unwrap(), req.prompt);
        let argv = std::fs::read_to_string(args).unwrap();
        assert!(argv.lines().any(|arg| arg == "/dev/stdin"));
        assert!(!argv.contains("private request bytes"));
    }

    #[test]
    fn mock_echo_worker_is_deterministic_and_honestly_labeled() {
        let eng = MockEchoWorker::new("unit-test-worker");
        let req1 = InferenceRequest {
            job_id: 1,
            model_id: 7,
            mode: JobMode::Optimistic,
            prompt: b"hello dark inference".to_vec(),
            model_ptq1_root: [0xAB; 32],
        };
        let req2 = InferenceRequest {
            prompt: b"different prompt".to_vec(),
            ..req1.clone()
        };
        let out1a = eng.infer(&req1).unwrap();
        let out1b = eng.infer(&req1).unwrap();
        let out2 = eng.infer(&req2).unwrap();
        assert_eq!(out1a.settled_root, out1b.settled_root);
        assert_eq!(out1a.completion, out1b.completion);
        assert_ne!(out1a.settled_root, out2.settled_root);
        let text = String::from_utf8(out1a.completion).unwrap();
        assert!(text.starts_with("[mock-echo:unit-test-worker"));
    }

    #[test]
    fn ptq1_matrix_worker_emits_valid_ptj1_witness_and_detects_tamper() {
        let worker = Ptq1MatrixWorker::new(2, 128)
            .unwrap()
            .with_weight_tiles(super::bonsai_column::packed_weights())
            .unwrap();
        let req = InferenceRequest {
            job_id: 42,
            model_id: 1,
            mode: JobMode::Optimistic,
            prompt: include_bytes!("../../dreggference-col-dispute/tests/fixtures/bonsai_rows.i40")
                [..51200]
                .to_vec(),
            model_ptq1_root: super::bonsai_column::ROOT,
        };
        let mut mismatched = req.clone();
        mismatched.model_ptq1_root[0] ^= 1;
        assert!(worker.execute_ptj1(&mismatched, 1, 17).is_err());
        let w = worker.execute_ptj1(&req, 1, 17).unwrap();
        assert_eq!(w.n, 128);
        assert_eq!(w.m, 2);
        assert_eq!(w.row_t, 1);
        assert_eq!(w.col_j, 17);

        // Verify all 40 PTC1 tile openings against weight_root and extract column 17.
        let w_depth = (PTJ1_GROUPS).next_power_of_two().trailing_zeros() as usize; // 6
        let record_len = PTJ1_TILE_BYTES + 32 * w_depth;
        assert_eq!(w.col_tile_proofs.len(), PTJ1_GROUPS * record_len);
        let mut extracted_col = vec![0u8; PTJ1_GROUPS * (PTQ1_BLOCK_BYTES + 1)];
        for bl in 0..PTJ1_GROUPS {
            let rec = &w.col_tile_proofs[bl * record_len..(bl + 1) * record_len];
            let (tile, path) = rec.split_at(PTJ1_TILE_BYTES);
            let mut h_leaf = TurboShake256::new(0x10);
            h_leaf
                .absorb(b"P")
                .absorb_u32(bl as u32)
                .absorb_u32(0u32)
                .absorb(tile);
            let mut acc = h_leaf.digest32();
            let mut idx = bl;
            for sib in path.chunks_exact(32) {
                let sib_arr: [u8; 32] = sib.try_into().unwrap();
                acc = if idx & 1 == 0 {
                    node_hash(&acc, &sib_arr)
                } else {
                    node_hash(&sib_arr, &acc)
                };
                idx >>= 1;
            }
            assert_eq!(acc, w.weight_root, "PTC1 tile proof bl={bl} must verify");
            let col = 17usize;
            let dst = bl * (PTQ1_BLOCK_BYTES + 1);
            extracted_col[dst..dst + PTQ1_BLOCK_BYTES]
                .copy_from_slice(&tile[col * PTQ1_BLOCK_BYTES..(col + 1) * PTQ1_BLOCK_BYTES]);
            extracted_col[dst + PTQ1_BLOCK_BYTES] = tile[PTJ1_GROUP * PTQ1_BLOCK_BYTES + col];
        }

        // Verify PTJ1 resolve_witness (Bc-i40 row proof, Yq5 cell proof, and exact dot mod Q5).
        let (row_bytes, tail) = w.resolve_witness.split_at(5 * PTJ1_K);
        let (claimed_bytes, paths) = tail.split_at(8);
        let claimed = u64::from_le_bytes(claimed_bytes.try_into().unwrap());
        assert_eq!(claimed, w.value_q5);
        assert_eq!(ptj1_dot_q5(row_bytes, &extracted_col), claimed);

        let row_depth = 1usize; // m = 2 => depth 1
        let out_depth = 8usize; // m*n = 256 => depth 8
        let (row_path, out_path) = paths.split_at(32 * row_depth);
        assert_eq!(out_path.len(), 32 * out_depth);

        let mut r_acc = sha256_parts(&[PTJ1_ROW_DOMAIN, &1u32.to_le_bytes(), row_bytes]);
        let mut r_idx = 1usize;
        for sib in row_path.chunks_exact(32) {
            let s: [u8; 32] = sib.try_into().unwrap();
            r_acc = if r_idx & 1 == 0 {
                sha256_matrix_node(&r_acc, &s)
            } else {
                sha256_matrix_node(&s, &r_acc)
            };
            r_idx >>= 1;
        }
        assert_eq!(r_acc, w.input_root);

        let mut o_acc = sha256_parts(&[
            PTJ1_OUTPUT_DOMAIN,
            &1u32.to_le_bytes(),
            &17u32.to_le_bytes(),
            &claimed.to_le_bytes(),
        ]);
        let mut o_idx = 1 * 128 + 17;
        for sib in out_path.chunks_exact(32) {
            let s: [u8; 32] = sib.try_into().unwrap();
            o_acc = if o_idx & 1 == 0 {
                sha256_matrix_node(&o_acc, &s)
            } else {
                sha256_matrix_node(&s, &o_acc)
            };
            o_idx >>= 1;
        }
        assert_eq!(o_acc, w.output_root);

        // InferenceBackend output reports structured PTJ1 digest (never echoes prompt as LLM text).
        let out = worker.infer(&req).unwrap();
        let s = String::from_utf8(out.completion).unwrap();
        assert!(s.starts_with("ptq1-matrix|model=1|job=42|dims=2x5120x128|"));
        assert!(!s.contains("response to:"));
    }
}

/// Publish a content-addressed matrix atomically. Concurrent retries must agree byte for byte.
pub fn store_matrix_blob(
    dir: &std::path::Path,
    root: &[u8; 32],
    bytes: &[u8],
) -> std::io::Result<()> {
    use std::io::Write;
    let dest = dir.join(bs58::encode(root).into_string());
    let mut tmp = tempfile::NamedTempFile::new_in(dir)?;
    tmp.write_all(bytes)?;
    if let Err(e) = tmp.persist_noclobber(&dest) {
        if e.error.kind() != std::io::ErrorKind::AlreadyExists {
            return Err(e.error);
        }
        if std::fs::read(dest)? != bytes {
            return Err(std::io::Error::new(
                std::io::ErrorKind::InvalidData,
                "matrix object collision",
            ));
        }
    }
    Ok(())
}

/// One-time, full-width additive pad over the exact PTJ1 modulus. The caller
/// keeps the correction rows private and publishes only the masked matrix.
pub struct MaskedRows {
    pub public: Vec<u8>,
    pub input_root: [u8; 32],
    private_pad: zeroize::Zeroizing<Vec<u8>>,
}
impl MaskedRows {
    pub fn new(rows: &[u8]) -> Result<Self, InferenceError> {
        Self::from_pad(rows, Self::sample_pad(rows.len()))
    }
    fn sample_pad(len: usize) -> zeroize::Zeroizing<Vec<u8>> {
        use rand_core::{OsRng, RngCore};
        let mut pad = zeroize::Zeroizing::new(Vec::with_capacity(len));
        let q = PTJ1_Q5 as u64;
        let threshold = q.wrapping_neg() % q;
        for _ in 0..len / 5 {
            let r = loop {
                let sample = OsRng.next_u64();
                if sample >= threshold {
                    break (sample % q) as i64;
                }
            };
            let centered = if r > PTJ1_Q5 / 2 { r - PTJ1_Q5 } else { r };
            pad.extend_from_slice(&centered.to_le_bytes()[..5]);
        }
        pad
    }

    fn from_pad(rows: &[u8], pad: zeroize::Zeroizing<Vec<u8>>) -> Result<Self, InferenceError> {
        if rows.is_empty() || rows.len() % (5 * PTJ1_K) != 0 || rows.len() != pad.len() {
            return Err(InferenceError::InvalidMatrixDims(
                "expected complete i40 rows and matching pad".into(),
            ));
        }
        let mut public = Vec::with_capacity(rows.len());
        for (input, mask) in rows.chunks_exact(5).zip(pad.chunks_exact(5)) {
            let v = (signed_i40(input) + signed_i40(mask)).rem_euclid(PTJ1_Q5);
            let centered = if v > PTJ1_Q5 / 2 { v - PTJ1_Q5 } else { v };
            public.extend_from_slice(&centered.to_le_bytes()[..5]);
        }
        let leaves: Vec<_> = public
            .chunks_exact(5 * PTJ1_K)
            .enumerate()
            .map(|(i, row)| sha256_parts(&[PTJ1_ROW_DOMAIN, &(i as u32).to_le_bytes(), row]))
            .collect();
        let root = build_merkle_tree(&leaves, sha256_matrix_node)
            .last()
            .unwrap()[0];
        Ok(Self {
            public,
            input_root: root,
            private_pad: pad,
        })
    }
    pub fn recover(
        &self,
        worker: &Ptq1MatrixWorker,
        model_root: [u8; 32],
        output_root: [u8; 32],
        masked: &[u64],
    ) -> Result<Vec<u64>, InferenceError> {
        MatrixCorrection::prepare(worker, model_root, &self.private_pad)?
            .recover(output_root, masked)
    }
}

/// Offline one-time additive mask and its product with the registered weights.
pub struct MatrixHint {
    pad: zeroize::Zeroizing<Vec<u8>>,
    correction: MatrixCorrection,
    root: [u8; 32],
}

pub struct MatrixCorrection {
    rows: u32,
    cols: u32,
    product: zeroize::Zeroizing<Vec<u64>>,
}

impl MatrixHint {
    pub fn prepare(worker: &Ptq1MatrixWorker) -> Result<Self, InferenceError> {
        let root = worker.weight_root()?;
        let len = usize::try_from(worker.m_rows)
            .unwrap()
            .checked_mul(5 * PTJ1_K)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("hint dimensions overflow".into()))?;
        let pad = MaskedRows::sample_pad(len);
        let correction = MatrixCorrection::prepare(worker, root, &pad)?;
        Ok(Self {
            pad,
            correction,
            root,
        })
    }

    pub fn write_new(&self, path: &std::path::Path) -> Result<(), InferenceError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(std::path::Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(dir)?;
        file.write_all(b"PMH1")?;
        file.write_all(&self.root)?;
        file.write_all(&self.correction.rows.to_le_bytes())?;
        file.write_all(&self.correction.cols.to_le_bytes())?;
        file.write_all(&self.pad)?;
        for value in self.correction.product.iter() {
            file.write_all(&value.to_le_bytes())?;
        }
        file.as_file().sync_all()?;
        file.persist_noclobber(path).map_err(|e| e.error)?;
        Ok(())
    }

    /// Atomically consume the selected private file before publishing masked rows.
    pub fn consume(
        path: &std::path::Path,
        rows: u32,
        cols: u32,
        root: [u8; 32],
    ) -> Result<Self, InferenceError> {
        use std::io::Read;
        let invalid =
            || InferenceError::InvalidMatrixDims("hint differs from the registered model".into());
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(std::path::Path::new("."));
        let claim = tempfile::tempdir_in(dir)?;
        let claimed = claim.path().join("used");
        std::fs::rename(path, &claimed)?;
        let mut file = std::fs::File::open(&claimed)?;
        let mut header = [0; 44];
        file.read_exact(&mut header)?;
        if &header[..4] != b"PMH1"
            || header[4..36] != root
            || header[36..40] != rows.to_le_bytes()
            || header[40..44] != cols.to_le_bytes()
        {
            return Err(invalid());
        }
        let pad_len = (rows as usize)
            .checked_mul(5 * PTJ1_K)
            .ok_or_else(invalid)?;
        let cells = (rows as usize)
            .checked_mul(cols as usize)
            .ok_or_else(invalid)?;
        let bytes = cells
            .checked_mul(8)
            .and_then(|n| n.checked_add(pad_len))
            .and_then(|n| n.checked_add(44))
            .ok_or_else(invalid)?;
        if file.metadata()?.len() != bytes as u64 {
            return Err(invalid());
        }
        let mut pad = zeroize::Zeroizing::new(vec![0; pad_len]);
        file.read_exact(&mut pad)?;
        let mut product = zeroize::Zeroizing::new(Vec::with_capacity(cells));
        let mut value = [0; 8];
        let mut reader = std::io::BufReader::new(file);
        for _ in 0..cells {
            reader.read_exact(&mut value)?;
            let w = u64::from_le_bytes(value);
            if w >= PTJ1_Q5 as u64 {
                return Err(invalid());
            }
            product.push(w);
        }
        Ok(Self {
            root,
            pad,
            correction: MatrixCorrection {
                rows,
                cols,
                product,
            },
        })
    }

    pub fn mask(
        self,
        rows: &[u8],
        root: [u8; 32],
    ) -> Result<(MaskedRows, MatrixCorrection), InferenceError> {
        if self.root != root {
            return Err(InferenceError::InvalidMatrixDims(
                "hint weight root mismatch".into(),
            ));
        }
        Ok((MaskedRows::from_pad(rows, self.pad)?, self.correction))
    }
}

impl MatrixCorrection {
    fn prepare(
        worker: &Ptq1MatrixWorker,
        model_root: [u8; 32],
        pad: &[u8],
    ) -> Result<Self, InferenceError> {
        let mut request = InferenceRequest {
            job_id: 0,
            model_id: 0,
            mode: JobMode::Optimistic,
            prompt: pad.to_vec(),
            model_ptq1_root: model_root,
        };
        let result = worker.execute_ptj1(&request, 0, 0);
        zeroize::Zeroize::zeroize(&mut request.prompt);
        let result = result?;
        Ok(Self {
            rows: worker.m_rows,
            cols: worker.n_cols,
            product: zeroize::Zeroizing::new(result.masked_output),
        })
    }

    pub fn recover(
        &self,
        output_root: [u8; 32],
        masked: &[u64],
    ) -> Result<Vec<u64>, InferenceError> {
        if masked.iter().any(|v| *v >= PTJ1_Q5 as u64) {
            return Err(InferenceError::InvalidMatrixDims(
                "noncanonical masked output".into(),
            ));
        }
        let n = self.cols as usize;
        if masked.len()
            != (self.rows as usize)
                .checked_mul(n)
                .ok_or_else(|| InferenceError::InvalidMatrixDims("dimensions overflow".into()))?
        {
            return Err(InferenceError::InvalidMatrixDims(
                "output dimensions differ".into(),
            ));
        }
        let leaves: Vec<_> = masked
            .iter()
            .enumerate()
            .map(|(i, v)| {
                sha256_parts(&[
                    PTJ1_OUTPUT_DOMAIN,
                    &((i / n) as u32).to_le_bytes(),
                    &((i % n) as u32).to_le_bytes(),
                    &v.to_le_bytes(),
                ])
            })
            .collect();
        if build_merkle_tree(&leaves, sha256_matrix_node)
            .last()
            .unwrap()[0]
            != output_root
        {
            return Err(InferenceError::InvalidMatrixDims(
                "output root differs from settlement".into(),
            ));
        }
        if masked.len() != self.product.len() {
            return Err(InferenceError::InvalidMatrixDims(
                "output dimensions differ".into(),
            ));
        }
        Ok(masked
            .iter()
            .zip(self.product.iter())
            .map(|(v, pad)| (v + PTJ1_Q5 as u64 - pad) % PTJ1_Q5 as u64)
            .collect())
    }
}
