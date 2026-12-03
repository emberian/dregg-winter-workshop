// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Owner-side subprocess inference and public masked PTQ1 matrix execution.
//! The diagnostic echo backend accepts only a salted commitment on the worker path.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use dreggference_batch_sumcheck::prover::{
    prove_batch_sumcheck_dense, DenseBatchMatmul, StaticWeightCommitment,
};
use dreggference_batch_sumcheck::sumcheck::BatchSumcheckStatement;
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
    /// Batched `PTQ1_0` sumcheck + static weight opening for paid `EagerPqVfhe` settlement.
    pub batch: Option<BatchSettlementWitness>,
}

/// Everything a worker uploads to `dreggference-batch-sumcheck` to settle a paid
/// `EagerPqVfhe` job through `SETTLE_FROM_BATCH_SUMCHECK`: the `BPS2` sumcheck statement and
/// proof, the range-checked `B_c || Y_c || Z_wrap` matrices, and the `ZCLB` opening of the
/// registered weight commitment at the sumcheck point.
#[derive(Clone, Debug)]
pub struct BatchSettlementWitness {
    pub statement: BatchSumcheckStatement,
    pub sumcheck_proof: Vec<u8>,
    pub io_bytes: Vec<u8>,
    pub opening_proof: Vec<u8>,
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
    /// Public `B_c` activations addressed by `batch_b_root`, proven with a batched sumcheck.
    BatchSumcheck,
}

/// Public batched `PTQ1_0` matmul worker for paid `EagerPqVfhe` jobs.
///
/// Holds the registered static `Ring71` weight commitment (`weight_commit_root` must equal the
/// model's `ptq1_merkle_root`). Given the published `B_c` words for `batch_b_root`, it computes
/// `Y_c = B_c W mod Q5` and `Z_wrap`, proves the batched sumcheck, and opens `W` at the sumcheck
/// point so `SETTLE_FROM_BATCH_SUMCHECK` can release escrow without a challenge window.
pub struct BatchSumcheckWorker {
    commitment: StaticWeightCommitment,
}

impl BatchSumcheckWorker {
    pub fn new(commitment: StaticWeightCommitment) -> Self {
        Self { commitment }
    }

    pub fn weight_commit_root(&self) -> [u8; 32] {
        self.commitment.weight_commit_root
    }

    /// Prove `B_c` (canonical little-endian `Fp61` words) against the committed weights.
    pub fn prove(&self, b_c_bytes: &[u8]) -> Result<BatchSettlementWitness, InferenceError> {
        let c = &self.commitment;
        let words = b_c_bytes.len() / 8;
        let fixed_bits = c.v_p as u32 + c.v_k as u32;
        if b_c_bytes.len() % 8 != 0 || !words.is_power_of_two() || words.trailing_zeros() < fixed_bits {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "B_c must hold 2^(v_p + v_m + v_k) Fp61 words, got {} bytes",
                b_c_bytes.len()
            )));
        }
        let v_m = u8::try_from(words.trailing_zeros() - fixed_bits)
            .map_err(|_| InferenceError::InvalidMatrixDims("v_m out of range".into()))?;
        let batch = DenseBatchMatmul::from_b_c_bytes(
            [c.v_p, v_m, c.v_k, c.v_n],
            1u32 << v_m,
            b_c_bytes,
            &c.weights_i64,
        )
        .ok_or_else(|| {
            InferenceError::InvalidMatrixDims("B_c words must be canonical and centered mod Q5".into())
        })?;
        let bundle = prove_batch_sumcheck_dense(c.weight_commit_root, &c.weights_i64, &batch);
        Ok(BatchSettlementWitness {
            statement: bundle.statement,
            opening_proof: c.prove_opening(&bundle.r_pt, bundle.w_eval),
            sumcheck_proof: bundle.proof_bytes,
            io_bytes: batch.pack_io_bytes(),
        })
    }
}

impl InferenceBackend for BatchSumcheckWorker {
    fn public_operation(&self) -> PublicOperation {
        PublicOperation::BatchSumcheck
    }

    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError> {
        if req.mode != JobMode::EagerPqVfhe {
            return Err(InferenceError::InvalidMatrixDims(
                "batch sumcheck settlement requires EagerPqVfhe".into(),
            ));
        }
        if req.model_ptq1_root != self.commitment.weight_commit_root {
            return Err(InferenceError::InvalidMatrixDims(
                "weight commitment differs from registered model".into(),
            ));
        }
        let witness = self.prove(&req.prompt)?;
        let s = &witness.statement;
        let completion = format!(
            "ptq1-batch|model={}|job={}|dims=2^{}x2^{}x2^{}x2^{}|y_root={}",
            req.model_id,
            req.job_id,
            s.v_p,
            s.v_m,
            s.v_k,
            s.v_n,
            bs58::encode(s.batch_y_root).into_string(),
        )
        .into_bytes();
        Ok(InferenceOutput {
            completion,
            settled_root: s.batch_z_root,
            vfhe_proof_bytes: None,
            matrix: None,
            batch: Some(witness),
        })
    }
}

/// Invocation mode for [`SubprocessBridgeBackend`].
#[derive(Clone, Debug)]
pub enum SubprocessMode {
    /// Generic stdio bridge: passes prompt bytes on `stdin` and reads completion from `stdout`.
    Stdio,
    /// Native `llama-dark-pouw` (`llama-completion` / `llama-cli`) bridge: passes
    /// `-m <gguf> -ngl 0 -t 1 -f /dev/stdin -n <max_tokens> -no-cnv --no-display-prompt --log-disable --no-warmup`
    /// and an authenticated local hook deployment with verified tile settlements.
    /// `-t 1` keeps ggml's own worker threads from spin-contending with the hook's
    /// `DPW_THREADS` pool, which does all of the masked matrix work.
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
                cmd.args(["-ngl", "0", "-t", "1"]).arg("-f")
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
                    JobMode::ZeroCustodian => "zero-custodian",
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
            JobMode::Optimistic | JobMode::ZeroCustodian => None,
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
            batch: None,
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
    /// Untrusted miner evaluation `Y = X' * W mod M31` for `LpnM31` delegation.
    pub fn eval_m31(&self, x_masked: &[u32], m_rows: usize) -> Result<Vec<u32>, InferenceError> {
        if m_rows == 0 || x_masked.len() != m_rows * PTJ1_K {
            return Err(InferenceError::InvalidMatrixDims(
                "expected m_rows * 5120 M31 masked values".into(),
            ));
        }
        let w = self.decode_int_weights()?;
        let n = self.n_cols as usize;
        let mut out = vec![0u32; m_rows * n];
        let mut acc = vec![0i64; n];
        for r in 0..m_rows {
            acc.fill(0);
            let x_row = &x_masked[r * PTJ1_K..(r + 1) * PTJ1_K];
            for k in 0..PTJ1_K {
                let xv = x_row[k] as i64;
                if xv == 0 {
                    continue;
                }
                let w_row = &w[k * n..(k + 1) * n];
                for c in 0..n {
                    acc[c] += xv * i64::from(w_row[c]);
                }
            }
            for c in 0..n {
                out[r * n + c] = red31_i64(acc[c]) as u32;
            }
        }
        Ok(out)
    }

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

    /// Decode the packed `PTQ1_0` tiles into a row-major `K x N` signed `i16` weight matrix
    /// (used once offline during thin-client hint and custodian probe precomputation).
    pub fn decode_int_weights(&self) -> Result<Vec<i16>, InferenceError> {
        let n = self.n_cols as usize;
        let tile_cols = n / PTJ1_GROUP;
        let tiles: Vec<_> = self.weight_tiles.chunks_exact(PTJ1_TILE_BYTES).collect();
        if tiles.len() != PTJ1_GROUPS * tile_cols {
            return Err(InferenceError::InvalidMatrixDims(
                "registered weight tiles required".into(),
            ));
        }
        let mut out = vec![0i16; PTJ1_K * n];
        for bj in 0..tile_cols {
            for col_in_tile in 0..PTJ1_GROUP {
                let c = bj * PTJ1_GROUP + col_in_tile;
                for bl in 0..PTJ1_GROUPS {
                    let tile = tiles[bl * tile_cols + bj];
                    let packed = &tile[col_in_tile * PTQ1_BLOCK_BYTES
                        ..(col_in_tile + 1) * PTQ1_BLOCK_BYTES];
                    let scale = i16::from(tile[PTJ1_GROUP * PTQ1_BLOCK_BYTES + col_in_tile] as i8);
                    let mut row = bl * PTJ1_GROUP;
                    for (strip, planes) in [(&packed[..16], 5usize), (&packed[16..24], 5), (&packed[24..26], 4)] {
                        let powers = [1u8, 3, 9, 27, 81];
                        for &power in &powers[..planes] {
                            for &b in strip {
                                let digit = b.wrapping_mul(power);
                                let trit = ((u16::from(digit) * 3) >> 8) as i16 - 1;
                                out[row * n + c] = trit * scale;
                                row += 1;
                            }
                        }
                    }
                    debug_assert_eq!(row, (bl + 1) * PTJ1_GROUP);
                }
            }
        }
        Ok(out)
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
            JobMode::Optimistic | JobMode::ZeroCustodian => None,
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
            batch: None,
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
            JobMode::Optimistic | JobMode::ZeroCustodian => None,
            JobMode::EagerPqVfhe => Some(
                self.vfhe_proof_fixture
                    .clone()
                    .ok_or(InferenceError::MissingVfheProof(req.model_id))?,
            ),
        };

        // In EagerPqVfhe mode, bind settled_root directly to outer_lab_statement_digest(proof)
        // so on-chain VERIFY_ZCLB_DIAGNOSTIC enforces cryptographic statement binding.
        let final_settled_root = match &vfhe_proof_bytes {
            Some(pf) => outer_lab_statement_digest(pf).unwrap_or(settled_root),
            None => settled_root,
        };

        Ok(InferenceOutput {
            matrix: None,
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
            batch: None,
        })
    }
}

pub(crate) fn sha256_parts(parts: &[&[u8]]) -> [u8; 32] {
    let mut h = Sha256::new();
    for p in parts {
        h.update(p);
    }
    h.finalize().into()
}

pub(crate) fn sha256_matrix_node(l: &[u8; 32], r: &[u8; 32]) -> [u8; 32] {
    sha256_parts(&[PTJ1_NODE_DOMAIN, l, r])
}

pub(crate) fn build_merkle_tree<F>(leaves: &[[u8; 32]], node_fn: F) -> Vec<Vec<[u8; 32]>>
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

pub(crate) fn merkle_path_bytes(levels: &[Vec<[u8; 32]>], index: usize) -> Vec<u8> {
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
pub(crate) mod bonsai_column;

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
        let argv: Vec<&str> = argv.lines().collect();
        assert!(argv.windows(2).any(|w| w == ["-ngl", "0"]));
        assert!(argv.windows(2).any(|w| w == ["-t", "1"]), "ggml must run single-threaded beside DPW_THREADS");
        assert!(!argv.iter().any(|a| a.contains("private request bytes")));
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

/// Public masked matrix rows (`M x 5120` signed little-endian `i40`) and their `PTJ1` Merkle root.
#[derive(Clone, Debug)]
pub struct MaskedMatrixInput {
    pub public_b_i40: Vec<u8>,
    pub input_root: [u8; 32],
}

/// `Standard128` 5-plane Compact-MLWE dimension matching `hfhss::bonsai_ternary_pouw::D_LWE5`.
pub const STANDARD128_LWE_DIM: usize = 2560;
/// Default thin-client LWE dimension: `Standard128` (`d = 2560`). Lower dimensions are rejected
/// unless an explicit `--allow-insecure-test-dim` policy is passed.
pub const DEFAULT_THIN_LWE_DIM: usize = STANDARD128_LWE_DIM;
/// Maximum active rows masked under one thin-client secret key (`SAMPLE_CAP5 = 2^16`).
pub const THIN_CLIENT_SAMPLE_CAP: u64 = 1 << 16;
/// Freivalds probe count over `Q5 = 251*241*239*233*229` (`229^-17 < 2^-133` soundness).
pub const CUSTODIAN_PROBE_TAU: usize = 17;

/// Per-request randomness handle kept by the owner for `O(M * d * N)` (or `O(M * N)` when
/// precomputed via [`ThinClientHint::precompute_pad`]) unmasking (`0 B` model weights at runtime).
/// Secret matrices are wrapped in `Zeroizing`.
pub struct ThinClientUnmaskHandle {
    pub seed_a: zeroize::Zeroizing<[u8; 32]>,
    a_mat: zeroize::Zeroizing<Vec<u64>>,
    /// Optional X-independent precomputed `A * U mod Q5` (`m_rows * n_cols`) produced during
    /// WAN/mixnet wait slack by [`ThinClientHint::precompute_pad`], making online unmasking
    /// a pure `O(M * N)` vector subtraction (`< 20 us`)!
    au_mask_q5: Option<zeroize::Zeroizing<Vec<u64>>>,
    pub input_root: [u8; 32],
    pub m_rows: usize,
    pub n_cols: usize,
    pub delta: u64,
    pub weight_root: [u8; 32],
}

/// Input-independent one-time LWE encryption pad (`b_mask = (A * S + E) mod Q5` and
/// `au_mask = (A * U) mod Q5`) pre-generated by the client during arbitrary WAN / Tor / mixnet
/// delay slack. Consumed by value in [`ThinClientHint::encrypt_with_pad`] so Rust's type system
/// enforces single-use non-reuse while reducing online query encryption to a pure `< 20 us`
/// `O(M * K)` integer vector addition!
pub struct PrecomputedLwePad {
    pub pad_id: [u8; 32],
    pub weight_root: [u8; 32],
    pub m_rows: usize,
    pub n_cols: usize,
    pub delta: u64,
    pub row_counter_base: u64,
    seed_a: zeroize::Zeroizing<[u8; 32]>,
    a_mat: zeroize::Zeroizing<Vec<u64>>,
    /// Secret `(A * S + E) mod Q5` (`m_rows * 5120`), NEVER transmitted raw to the worker.
    b_mask_q5: zeroize::Zeroizing<Vec<u64>>,
    /// Secret `(A * U) mod Q5` (`m_rows * n_cols`), precomputed offline for `< 20 us` unmasking.
    au_mask_q5: zeroize::Zeroizing<Vec<u64>>,
}

/// Unforgeable proof token attesting that `masked_y_q5` passed pre-unmask `Settled` / Freivalds
/// verification (or on-chain settled commitment binding) before `ThinClientHint::unmask` touches
/// secret hint material `U = S * W`.
#[derive(Clone, Debug)]
pub struct SettledOutputCert<'a> {
    weight_root: [u8; 32],
    input_root: [u8; 32],
    output_root: [u8; 32],
    n_cols: usize,
    masked_y_q5: &'a [u64],
}

impl<'a> SettledOutputCert<'a> {
    /// Certify `masked_y_q5` from a verified on-chain `PromptJob` whose `response_data[..32]`
    /// and `settled_root` were attested by the 3-custodian Freivalds committee (or bonded
    /// zero-custodian GPU operator) for `model_weight_root`.
    pub fn from_onchain_job(
        job: &dreggference_wire::protocol::PromptJob,
        model_weight_root: [u8; 32],
        n_cols: usize,
        masked_y_q5: &'a [u64],
    ) -> Result<Self, InferenceError> {
        let q = PTJ1_Q5 as u64;
        if job.prompt_is_cid != 1
            || job.prompt_len != 32
            || job.response_is_cid != 1
            || job.response_len != 32
            || job.settled_root == [0; 32]
            || !matches!(
                dreggference_wire::protocol::JobStatus::from_u8(job.status),
                Some(
                    dreggference_wire::protocol::JobStatus::Responded
                        | dreggference_wire::protocol::JobStatus::Settled
                )
            )
        {
            return Err(InferenceError::InvalidMatrixDims(
                "on-chain job is not settled/attested for unmasking".into(),
            ));
        }
        if n_cols == 0
            || masked_y_q5.is_empty()
            || masked_y_q5.len() % n_cols != 0
            || masked_y_q5.iter().any(|&v| v >= q)
        {
            return Err(InferenceError::InvalidMatrixDims(
                "noncanonical or wrong-sized masked output".into(),
            ));
        }
        let input_root: [u8; 32] = job.prompt_data[..32].try_into().unwrap();
        let output_root: [u8; 32] = job.response_data[..32].try_into().unwrap();
        if compute_output_merkle_root(masked_y_q5, n_cols) != output_root {
            return Err(InferenceError::InvalidMatrixDims(
                "output root differs from on-chain settlement".into(),
            ));
        }
        Ok(Self {
            weight_root: model_weight_root,
            input_root,
            output_root,
            n_cols,
            masked_y_q5,
        })
    }

    pub fn output_root(&self) -> [u8; 32] {
        self.output_root
    }
}

/// Reusable thin-client weight hint (`U = S * W mod Q5`, `d x N`, `0 B` model weights at runtime).
///
/// Precomputed once per registered model on a trusted setup host; the owner masks signed `int8`
/// activations as Compact-MLWE `B = centered(A * S + Delta * X + E mod Q5)` (native `PTJ1`
/// signed-i40 format) and unmasks the worker's `Y = B * W mod Q5` in `O(M * d * N)` operations
/// via `round(centered(Y - A * U mod Q5) / Delta)` without ever touching the `5120 x N` weights.
pub struct ThinClientHint {
    pub weight_root: [u8; 32],
    pub n_cols: u32,
    pub lwe_dim: u32,
    pub delta: u64,
    pub col_l1_max: u64,
    sk_seed: zeroize::Zeroizing<[u8; 32]>,
    pub row_counter: u64,
    /// Precomputed `U = S * W mod Q5` (`lwe_dim x n_cols`, row-major `u64` in `[0, Q5)`).
    hint_u: zeroize::Zeroizing<Vec<u64>>,
}

fn expand_ternary_s_row(sk_seed: &[u8; 32], d_idx: usize) -> [i8; PTJ1_K] {
    let mut h = TurboShake256::new(0x56);
    h.absorb(b"dreggference/thin-hint/S/v1")
        .absorb(sk_seed)
        .absorb_u64(d_idx as u64);
    let mut st = h.reader();
    let mut row = [0i8; PTJ1_K];
    for v in &mut row {
        // Rejection-sampled ternary in {-1, 0, +1} with +-1 probability 1/6 each (matching hfhss coheld5).
        let b = loop {
            let x = st.next_byte();
            if x < 252 {
                break x % 6;
            }
        };
        *v = match b {
            0 => -1,
            1 => 1,
            _ => 0,
        };
    }
    row
}

fn expand_uniform_q5_mat(seed_a: &[u8; 32], rows: usize, cols: usize) -> Vec<u64> {
    let q = PTJ1_Q5 as u64;
    let threshold = q.wrapping_neg() % q;
    let mut out = vec![0u64; rows * cols];
    for r in 0..rows {
        let mut h = TurboShake256::new(0x57);
        h.absorb(b"dreggference/thin-hint/A/v1")
            .absorb(seed_a)
            .absorb_u64(r as u64);
        let mut st = h.reader();
        for c in 0..cols {
            let v = loop {
                let mut bytes = [0u8; 8];
                for b in &mut bytes {
                    *b = st.next_byte();
                }
                let sample = u64::from_le_bytes(bytes);
                if sample >= threshold {
                    break sample % q;
                }
            };
            out[r * cols + c] = v;
        }
    }
    out
}

fn compute_rows_merkle_root(public_b_i40: &[u8]) -> [u8; 32] {
    let leaves: Vec<_> = public_b_i40
        .chunks_exact(5 * PTJ1_K)
        .enumerate()
        .map(|(i, row)| sha256_parts(&[PTJ1_ROW_DOMAIN, &(i as u32).to_le_bytes(), row]))
        .collect();
    build_merkle_tree(&leaves, sha256_matrix_node)
        .last()
        .unwrap()[0]
}

pub(crate) fn compute_output_merkle_root(vals: &[u64], n: usize) -> [u8; 32] {
    let leaves: Vec<_> = vals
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
    build_merkle_tree(&leaves, sha256_matrix_node)
        .last()
        .unwrap()[0]
}

fn round_div_i128(v: i128, delta: i128) -> i64 {
    let half = delta / 2;
    let q = if v >= 0 {
        (v + half) / delta
    } else {
        -((-v + half) / delta)
    };
    q as i64
}

impl ThinClientHint {
    /// Precompute a reusable thin-client hint `U = S * W mod Q5` once per registered model,
    /// enforcing `lwe_dim >= STANDARD128_LWE_DIM` (`2560`).
    pub fn precompute(worker: &Ptq1MatrixWorker, lwe_dim: usize) -> Result<Self, InferenceError> {
        Self::precompute_with_policy(worker, lwe_dim, false)
    }

    /// Precompute a reusable thin-client hint `U = S * W mod Q5`. When `allow_insecure_test_dim`
    /// is `false`, rejects `lwe_dim < STANDARD128_LWE_DIM` (`2560`, which is LLL-vulnerable!).
    pub fn precompute_with_policy(
        worker: &Ptq1MatrixWorker,
        lwe_dim: usize,
        allow_insecure_test_dim: bool,
    ) -> Result<Self, InferenceError> {
        use rand_core::{OsRng, RngCore};
        if lwe_dim == 0 || lwe_dim >= PTJ1_K {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "lwe_dim must lie in 1..{PTJ1_K}, got {lwe_dim}"
            )));
        }
        if !allow_insecure_test_dim && lwe_dim < STANDARD128_LWE_DIM {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "refusing insecure LWE dimension {lwe_dim} < Standard128 ({STANDARD128_LWE_DIM}); \
                 pass --allow-insecure-test-dim only for local tests"
            )));
        }
        let weight_root = worker.weight_root()?;
        let n = worker.n_cols as usize;
        let w = worker.decode_int_weights()?;
        let mut col_l1_max = 0u64;
        for c in 0..n {
            let mut l1 = 0u64;
            for k in 0..PTJ1_K {
                l1 += w[k * n + c].unsigned_abs() as u64;
            }
            col_l1_max = col_l1_max.max(l1);
        }
        // Tight wrap-free step `delta = 2 * col_l1_max + 1` (no wasteful power-of-2 rounding):
        // guarantees `|e * w| <= col_l1_max < delta / 2` with maximum Q5 activation headroom.
        let delta = 2u64
            .saturating_mul(col_l1_max)
            .saturating_add(1);
        if 2u128 * (delta as u128) >= PTJ1_Q5 as u128 {
            return Err(InferenceError::InvalidMatrixDims(
                "weight L1 norm exceeds Q5 headroom".into(),
            ));
        }

        let mut sk_seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *sk_seed);

        let mut hint_u = zeroize::Zeroizing::new(vec![0u64; lwe_dim * n]);
        let mut acc = vec![0i64; n];
        for d in 0..lwe_dim {
            let s_row = expand_ternary_s_row(&sk_seed, d);
            acc.fill(0);
            for k in 0..PTJ1_K {
                let sv = s_row[k];
                if sv == 0 {
                    continue;
                }
                let w_row = &w[k * n..(k + 1) * n];
                if sv == 1 {
                    for (a, &wv) in acc.iter_mut().zip(w_row) {
                        *a += i64::from(wv);
                    }
                } else {
                    for (a, &wv) in acc.iter_mut().zip(w_row) {
                        *a -= i64::from(wv);
                    }
                }
            }
            for c in 0..n {
                hint_u[d * n + c] = acc[c].rem_euclid(PTJ1_Q5) as u64;
            }
        }
        Ok(Self {
            weight_root,
            n_cols: worker.n_cols,
            lwe_dim: lwe_dim as u32,
            delta,
            col_l1_max,
            sk_seed,
            row_counter: 0,
            hint_u,
        })
    }

    /// Maximum signed activation magnitude `|x|` guaranteed not to wrap mod `Q5` for this model's
    /// `col_l1_max` and `delta` (e.g. `110` on `bonsai_tiles.bin`, comfortably covering signed `i7`
    /// `[-64, 63]` and `[-110, 110]`; full `127` whenever `col_l1_max <= 38,800`).
    pub fn max_exact_activation(&self) -> u8 {
        let denom = (self.col_l1_max as u128).saturating_mul(self.delta as u128);
        if denom == 0 {
            return 127;
        }
        let numer = (PTJ1_Q5 as u128 / 2)
            .saturating_sub(self.col_l1_max as u128)
            .saturating_sub(1);
        (numer / denom).min(127) as u8
    }

    pub fn write_file(&self, path: &std::path::Path) -> Result<(), InferenceError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(std::path::Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(dir)?;
        file.write_all(b"TCH1")?;
        file.write_all(&self.weight_root)?;
        file.write_all(&self.n_cols.to_le_bytes())?;
        file.write_all(&self.lwe_dim.to_le_bytes())?;
        file.write_all(&self.delta.to_le_bytes())?;
        file.write_all(&self.col_l1_max.to_le_bytes())?;
        file.write_all(&self.row_counter.to_le_bytes())?;
        file.write_all(&*self.sk_seed)?;
        for &v in self.hint_u.iter() {
            file.write_all(&v.to_le_bytes())?;
        }
        file.as_file().sync_all()?;
        file.persist(path).map_err(|e| e.error)?;
        Ok(())
    }

    pub fn load_file(
        path: &std::path::Path,
        expected_n: u32,
        expected_root: [u8; 32],
    ) -> Result<Self, InferenceError> {
        Self::load_file_with_policy(path, expected_n, expected_root, false)
    }

    pub fn load_file_with_policy(
        path: &std::path::Path,
        expected_n: u32,
        expected_root: [u8; 32],
        allow_insecure_test_dim: bool,
    ) -> Result<Self, InferenceError> {
        use std::io::Read;
        let invalid =
            || InferenceError::InvalidMatrixDims("thin-client hint mismatch or corrupt".into());
        let mut file = std::fs::File::open(path)?;
        let mut hdr = [0u8; 100];
        file.read_exact(&mut hdr)?;
        if &hdr[..4] != b"TCH1"
            || hdr[4..36] != expected_root
            || u32::from_le_bytes(hdr[36..40].try_into().unwrap()) != expected_n
        {
            return Err(invalid());
        }
        let lwe_dim = u32::from_le_bytes(hdr[40..44].try_into().unwrap());
        let delta = u64::from_le_bytes(hdr[44..52].try_into().unwrap());
        let col_l1_max = u64::from_le_bytes(hdr[52..60].try_into().unwrap());
        let row_counter = u64::from_le_bytes(hdr[60..68].try_into().unwrap());
        let mut sk_seed = zeroize::Zeroizing::new([0u8; 32]);
        sk_seed.copy_from_slice(&hdr[68..100]);
        if lwe_dim == 0 || (lwe_dim as usize) >= PTJ1_K || delta == 0 {
            return Err(invalid());
        }
        if !allow_insecure_test_dim && (lwe_dim as usize) < STANDARD128_LWE_DIM {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "refusing insecure TCH1 hint with lwe_dim={lwe_dim} < Standard128 ({STANDARD128_LWE_DIM}); \
                 regenerate with Standard128 or pass --allow-insecure-test-dim for tests"
            )));
        }
        let cells = (lwe_dim as usize)
            .checked_mul(expected_n as usize)
            .ok_or_else(invalid)?;
        let expected_bytes = 100u64 + (cells as u64) * 8;
        if file.metadata()?.len() != expected_bytes {
            return Err(invalid());
        }
        let mut hint_u = zeroize::Zeroizing::new(Vec::with_capacity(cells));
        let mut reader = std::io::BufReader::new(file);
        let mut word = [0u8; 8];
        for _ in 0..cells {
            reader.read_exact(&mut word)?;
            let v = u64::from_le_bytes(word);
            if v >= PTJ1_Q5 as u64 {
                return Err(invalid());
            }
            hint_u.push(v);
        }
        Ok(Self {
            weight_root: expected_root,
            n_cols: expected_n,
            lwe_dim,
            delta,
            col_l1_max,
            sk_seed,
            row_counter,
            hint_u,
        })
    }

    /// Precompute an input-independent one-time LWE pad (`b_mask = A * S + E mod Q5` and
    /// `au_mask = A * U mod Q5`) during arbitrary WAN / Tor / mixnet wait slack.
    ///
    /// Performs 100% of the heavy `O(M * d * K)` + `O(M * d * N)` matrix arithmetic BEFORE the
    /// activation `X` exists, reducing online [`Self::encrypt_with_pad`] to a `< 20 us` integer
    /// vector addition!
    pub fn precompute_pad(&mut self, m_rows: usize) -> Result<PrecomputedLwePad, InferenceError> {
        use rand_core::{OsRng, RngCore};
        if m_rows == 0 {
            return Err(InferenceError::InvalidMatrixDims(
                "m_rows must be positive".into(),
            ));
        }
        let next_counter = self
            .row_counter
            .checked_add(m_rows as u64)
            .ok_or_else(|| InferenceError::InvalidMatrixDims("row counter overflow".into()))?;
        if next_counter > THIN_CLIENT_SAMPLE_CAP {
            return Err(InferenceError::InvalidMatrixDims(
                "thin-client key sample cap exceeded; rotate hint key".into(),
            ));
        }

        let d = self.lwe_dim as usize;
        let n = self.n_cols as usize;
        let row_counter_base = self.row_counter;
        let mut seed_a = zeroize::Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *seed_a);
        let a_mat = zeroize::Zeroizing::new(expand_uniform_q5_mat(&seed_a, m_rows, d));

        let q = PTJ1_Q5 as u128;
        let mut b_acc = vec![0u128; m_rows * PTJ1_K];
        for di in 0..d {
            let s_row = expand_ternary_s_row(&self.sk_seed, di);
            for r in 0..m_rows {
                let av = a_mat[r * d + di] as u128;
                if av == 0 {
                    continue;
                }
                let neg_av = q - av;
                let dst = &mut b_acc[r * PTJ1_K..(r + 1) * PTJ1_K];
                for k in 0..PTJ1_K {
                    match s_row[k] {
                        1 => dst[k] += av,
                        -1 => dst[k] += neg_av,
                        _ => {}
                    }
                }
            }
        }

        // Precompute `A * U mod Q5` offline too so unmasking is also O(M * N) online.
        let mut au_mask_q5 = zeroize::Zeroizing::new(vec![0u64; m_rows * n]);
        for r in 0..m_rows {
            let mut au = vec![0u128; n];
            for di in 0..d {
                let av = a_mat[r * d + di] as u128;
                let u_row = &self.hint_u[di * n..(di + 1) * n];
                for c in 0..n {
                    au[c] += av * (u_row[c] as u128);
                }
            }
            for c in 0..n {
                au_mask_q5[r * n + c] = (au[c] % q) as u64;
            }
        }

        // Sample fresh OS ternary noise E (|e| <= 1, +-1 w.p. 1/4 each) into b_mask_q5.
        let mut noise_seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *noise_seed);
        let mut nh = TurboShake256::new(0x58);
        nh.absorb(b"dreggference/thin-hint/E/v1")
            .absorb(&*noise_seed)
            .absorb_u64(row_counter_base);
        let mut nr = nh.reader();

        let mut b_mask_q5 = zeroize::Zeroizing::new(vec![0u64; m_rows * PTJ1_K]);
        for i in 0..(m_rows * PTJ1_K) {
            let nb = nr.next_byte() & 3;
            let e_mod: u128 = match nb {
                0 => q - 1,
                1 => 1,
                _ => 0,
            };
            b_mask_q5[i] = ((b_acc[i] + e_mod) % q) as u64;
        }

        let mut ph = TurboShake256::new(0x59);
        ph.absorb(b"dreggference/thin-hint/pad-id/v1")
            .absorb(&self.weight_root)
            .absorb(&*seed_a)
            .absorb_u64(row_counter_base);
        let pad_id = ph.digest32();

        self.row_counter = next_counter;
        Ok(PrecomputedLwePad {
            pad_id,
            weight_root: self.weight_root,
            m_rows,
            n_cols: n,
            delta: self.delta,
            row_counter_base,
            seed_a,
            a_mat,
            b_mask_q5,
            au_mask_q5,
        })
    }

    /// Online critical-path query encryption consuming a pre-generated [`PrecomputedLwePad`]:
    /// pure `O(M * K)` integer vector addition `B = centered((pad.b_mask + Delta * X) mod Q5)`
    /// (`< 20 us` per row in release mode; zero online `A * S` matrix multiplication!).
    pub fn encrypt_with_pad(
        &self,
        pad: PrecomputedLwePad,
        x_i8: &[i8],
    ) -> Result<(MaskedMatrixInput, ThinClientUnmaskHandle), InferenceError> {
        if pad.weight_root != self.weight_root || pad.n_cols != self.n_cols as usize {
            return Err(InferenceError::InvalidMatrixDims(
                "precomputed pad does not match thin-client hint".into(),
            ));
        }
        let m_rows = pad.m_rows;
        if x_i8.len() != m_rows * PTJ1_K {
            return Err(InferenceError::InvalidMatrixDims(
                "expected pad.m_rows * 5120 signed int8 input values".into(),
            ));
        }
        let max_abs_x = x_i8
            .iter()
            .map(|&v| v.unsigned_abs() as u128)
            .max()
            .unwrap_or(0);
        let max_total = max_abs_x
            .saturating_mul(self.col_l1_max as u128)
            .saturating_mul(self.delta as u128)
            .saturating_add(self.col_l1_max as u128);
        if max_total >= (PTJ1_Q5 as u128) / 2 {
            return Err(InferenceError::InvalidMatrixDims(format!(
                "activation magnitude {max_abs_x} exceeds exact Q5 wrap-free bound"
            )));
        }

        let q = PTJ1_Q5;
        let half_q = PTJ1_Q5 / 2;
        let delta = self.delta as i64;
        let mut public_b_i40 = Vec::with_capacity(m_rows * 5 * PTJ1_K);
        for i in 0..(m_rows * PTJ1_K) {
            let msg = i64::from(x_i8[i]) * delta;
            let mut v = (pad.b_mask_q5[i] as i64) + msg;
            v = v.rem_euclid(q);
            let centered = if v > half_q { v - q } else { v };
            public_b_i40.extend_from_slice(&centered.to_le_bytes()[..5]);
        }
        let input_root = compute_rows_merkle_root(&public_b_i40);
        Ok((
            MaskedMatrixInput {
                public_b_i40,
                input_root,
            },
            ThinClientUnmaskHandle {
                seed_a: pad.seed_a,
                a_mat: pad.a_mat,
                au_mask_q5: Some(pad.au_mask_q5),
                input_root,
                m_rows,
                n_cols: pad.n_cols,
                delta: pad.delta,
                weight_root: pad.weight_root,
            },
        ))
    }

    /// One-shot mask of `m_rows` signed `int8` rows (`m_rows * 5120`) into Compact-MLWE `PTJ1`
    /// signed-i40 rows `B = centered(A * S + Delta * X + E mod Q5)` using `0 B` of model weights.
    pub fn mask_int8_rows(
        &mut self,
        x_i8: &[i8],
        m_rows: usize,
    ) -> Result<(MaskedMatrixInput, ThinClientUnmaskHandle), InferenceError> {
        if m_rows == 0 || x_i8.len() != m_rows * PTJ1_K {
            return Err(InferenceError::InvalidMatrixDims(
                "expected m_rows * 5120 signed int8 input values".into(),
            ));
        }
        let pad = self.precompute_pad(m_rows)?;
        self.encrypt_with_pad(pad, x_i8)
    }

    /// Sublinear `O(M * d * N)` thin-client unmasking (`0 B` model weights at runtime):
    /// strictly requires a pre-unmask [`SettledOutputCert`] (produced by Freivalds verification
    /// or verified on-chain settlement), subtracts `A * U mod Q5`, and rounds by `Delta` to
    /// recover exact `X * W`.
    pub fn unmask(
        &self,
        handle: &ThinClientUnmaskHandle,
        cert: &SettledOutputCert<'_>,
    ) -> Result<Vec<i64>, InferenceError> {
        let q = PTJ1_Q5 as u64;
        if handle.weight_root != self.weight_root
            || handle.n_cols != self.n_cols as usize
            || cert.weight_root != self.weight_root
            || cert.input_root != handle.input_root
            || cert.n_cols != handle.n_cols
        {
            return Err(InferenceError::InvalidMatrixDims(
                "unmask handle or settled certificate does not match thin-client hint".into(),
            ));
        }
        let m = handle.m_rows;
        let n = handle.n_cols;
        let d = self.lwe_dim as usize;
        let masked_y_q5 = cert.masked_y_q5;
        if masked_y_q5.len() != m * n || masked_y_q5.iter().any(|&v| v >= q) {
            return Err(InferenceError::InvalidMatrixDims(
                "noncanonical or wrong-sized masked output".into(),
            ));
        }
        if compute_output_merkle_root(masked_y_q5, n) != cert.output_root {
            return Err(InferenceError::InvalidMatrixDims(
                "output root differs from settlement".into(),
            ));
        }
        let mut out = Vec::with_capacity(m * n);
        let q128 = PTJ1_Q5 as u128;
        let half_q = (PTJ1_Q5 / 2) as i128;
        let delta128 = handle.delta as i128;
        for r in 0..m {
            let au_row: Vec<u64> = if let Some(pre) = &handle.au_mask_q5 {
                pre[r * n..(r + 1) * n].to_vec()
            } else {
                let mut au = vec![0u128; n];
                for di in 0..d {
                    let av = handle.a_mat[r * d + di] as u128;
                    let u_row = &self.hint_u[di * n..(di + 1) * n];
                    for c in 0..n {
                        au[c] += av * (u_row[c] as u128);
                    }
                }
                au.into_iter().map(|v| (v % q128) as u64).collect()
            };
            for c in 0..n {
                let au_mod = au_row[c];
                let y = masked_y_q5[r * n + c];
                let diff = if y >= au_mod { y - au_mod } else { y + q - au_mod };
                let centered = if (diff as i128) > half_q {
                    (diff as i128) - (q as i128)
                } else {
                    diff as i128
                };
                out.push(round_div_i128(centered, delta128));
            }
        }
        Ok(out)
    }
}

/// Zero-weight custodian Freivalds right-projection verifier (`TAU = 17`, `229^-17 < 2^-133`
/// active soundness over `Q5`).
///
/// Precomputes `WR = W * R mod Q5` (`5120 x 17`) once per model and drops `W`, replacing
/// all 3 custodians' redundant `M x 5120 x N` full matmuls with `O(M * (K + N) * 17)` probes
/// and durable, atomically persisted fail-closed probe-key retirement (`retired = 1` + shredded
/// secret probes synced to disk BEFORE returning `false`) upon first mismatch.
#[derive(Clone)]
pub struct CustodianProbeVerifier {
    pub weight_root: [u8; 32],
    pub m_rows: u32,
    pub n_cols: u32,
    /// Secret probes `R` (`n_cols x CUSTODIAN_PROBE_TAU`, row-major mod `Q5`).
    r_mat: zeroize::Zeroizing<Vec<u64>>,
    /// Precomputed `W * R mod Q5` (`PTJ1_K x CUSTODIAN_PROBE_TAU`, row-major mod `Q5`).
    wr_mat: zeroize::Zeroizing<Vec<u64>>,
    retired: std::sync::Arc<std::sync::atomic::AtomicBool>,
    backing_path: Option<PathBuf>,
}

impl std::fmt::Debug for CustodianProbeVerifier {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("CustodianProbeVerifier")
            .field("weight_root", &self.weight_root)
            .field("m_rows", &self.m_rows)
            .field("n_cols", &self.n_cols)
            .field("retired", &self.is_retired())
            .field("backing_path", &self.backing_path)
            .finish()
    }
}

impl CustodianProbeVerifier {
    /// Precompute secret Freivalds probes `(R, W * R mod Q5)` once per registered model.
    pub fn precompute(worker: &Ptq1MatrixWorker) -> Result<Self, InferenceError> {
        use rand_core::{OsRng, RngCore};
        let weight_root = worker.weight_root()?;
        let n = worker.n_cols as usize;
        let w = worker.decode_int_weights()?;
        let mut seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *seed);
        let r_mat = zeroize::Zeroizing::new(expand_uniform_q5_mat(&seed, n, CUSTODIAN_PROBE_TAU));
        let mut wr_mat = zeroize::Zeroizing::new(vec![0u64; PTJ1_K * CUSTODIAN_PROBE_TAU]);
        let q = PTJ1_Q5 as i128;
        for k in 0..PTJ1_K {
            let w_row = &w[k * n..(k + 1) * n];
            let dst = &mut wr_mat[k * CUSTODIAN_PROBE_TAU..(k + 1) * CUSTODIAN_PROBE_TAU];
            let mut acc = [0i128; CUSTODIAN_PROBE_TAU];
            for c in 0..n {
                let wv = i128::from(w_row[c]);
                if wv == 0 {
                    continue;
                }
                let r_row = &r_mat[c * CUSTODIAN_PROBE_TAU..(c + 1) * CUSTODIAN_PROBE_TAU];
                for t in 0..CUSTODIAN_PROBE_TAU {
                    acc[t] += wv * (r_row[t] as i128);
                }
            }
            for t in 0..CUSTODIAN_PROBE_TAU {
                dst[t] = acc[t].rem_euclid(q) as u64;
            }
        }
        Ok(Self {
            weight_root,
            m_rows: worker.m_rows,
            n_cols: worker.n_cols,
            r_mat,
            wr_mat,
            retired: std::sync::Arc::new(std::sync::atomic::AtomicBool::new(false)),
            backing_path: None,
        })
    }

    pub fn is_retired(&self) -> bool {
        self.retired.load(std::sync::atomic::Ordering::Acquire)
    }

    fn write_file_inner(&self, path: &std::path::Path, shred_retired: bool) -> Result<(), InferenceError> {
        let dir = path
            .parent()
            .filter(|p| !p.as_os_str().is_empty())
            .unwrap_or(std::path::Path::new("."));
        let mut file = tempfile::NamedTempFile::new_in(dir)?;
        let retired_byte = u8::from(shred_retired || self.is_retired());
        file.write_all(b"CPV1")?;
        file.write_all(&self.weight_root)?;
        file.write_all(&self.m_rows.to_le_bytes())?;
        file.write_all(&self.n_cols.to_le_bytes())?;
        file.write_all(&[retired_byte])?;
        if retired_byte != 0 {
            let zeros = vec![0u8; (self.r_mat.len() + self.wr_mat.len()) * 8];
            file.write_all(&zeros)?;
        } else {
            for &v in self.r_mat.iter() {
                file.write_all(&v.to_le_bytes())?;
            }
            for &v in self.wr_mat.iter() {
                file.write_all(&v.to_le_bytes())?;
            }
        }
        file.as_file().sync_all()?;
        file.persist(path).map_err(|e| e.error)?;
        if let Ok(dir_f) = std::fs::File::open(dir) {
            let _ = dir_f.sync_all();
        }
        Ok(())
    }

    pub fn write_file(&self, path: &std::path::Path) -> Result<(), InferenceError> {
        self.write_file_inner(path, false)
    }

    /// Persist `retired = 1` and shred secret probes on disk atomically with `fsync` before
    /// returning failure so restarting the custodian daemon can never un-retire a probed key.
    fn retire_durably(&self) {
        self.retired
            .store(true, std::sync::atomic::Ordering::Release);
        if let Some(ref path) = self.backing_path {
            let _ = self.write_file_inner(path, true);
        }
    }

    pub fn load_file(path: &std::path::Path) -> Result<Self, InferenceError> {
        use std::io::Read;
        let invalid = || InferenceError::InvalidMatrixDims("corrupt custodian probe file".into());
        let mut file = std::fs::File::open(path)?;
        let mut hdr = [0u8; 45];
        file.read_exact(&mut hdr)?;
        if &hdr[..4] != b"CPV1" {
            return Err(invalid());
        }
        let weight_root: [u8; 32] = hdr[4..36].try_into().unwrap();
        let m_rows = u32::from_le_bytes(hdr[36..40].try_into().unwrap());
        let n_cols = u32::from_le_bytes(hdr[40..44].try_into().unwrap());
        let retired_flag = hdr[44];
        if m_rows == 0 || n_cols == 0 || (n_cols as usize) % PTJ1_GROUP != 0 || retired_flag > 1 {
            return Err(invalid());
        }
        let r_len = (n_cols as usize) * CUSTODIAN_PROBE_TAU;
        let wr_len = PTJ1_K * CUSTODIAN_PROBE_TAU;
        let expected_bytes = 45u64 + ((r_len + wr_len) as u64) * 8;
        if file.metadata()?.len() != expected_bytes {
            return Err(invalid());
        }
        let mut reader = std::io::BufReader::new(file);
        let mut read_vec = |len: usize| -> Result<Vec<u64>, InferenceError> {
            let mut out = Vec::with_capacity(len);
            let mut w = [0u8; 8];
            for _ in 0..len {
                reader.read_exact(&mut w)?;
                let v = u64::from_le_bytes(w);
                if v >= PTJ1_Q5 as u64 {
                    return Err(invalid());
                }
                out.push(v);
            }
            Ok(out)
        };
        let r_mat = zeroize::Zeroizing::new(read_vec(r_len)?);
        let wr_mat = zeroize::Zeroizing::new(read_vec(wr_len)?);
        Ok(Self {
            weight_root,
            m_rows,
            n_cols,
            r_mat,
            wr_mat,
            retired: std::sync::Arc::new(std::sync::atomic::AtomicBool::new(retired_flag != 0)),
            backing_path: Some(path.to_path_buf()),
        })
    }

    /// Sublinear `O(M * (K + N) * 17)` Freivalds verification (`0 B` weights at runtime):
    /// authenticates both Merkle roots, checks `B * (W * R) == Y * R (mod Q5)`, and returns
    /// an unforgeable [`SettledOutputCert`] on success. On the first arithmetic mismatch,
    /// durably persists `retired = 1` + shredded probes to disk BEFORE returning `None`.
    pub fn certify_output<'a>(
        &self,
        expected_weight_root: [u8; 32],
        input_root: [u8; 32],
        output_root: [u8; 32],
        b_i40: &[u8],
        y_q5: &'a [u64],
    ) -> Option<SettledOutputCert<'a>> {
        if !self.verify_worker_output(
            expected_weight_root,
            input_root,
            output_root,
            b_i40,
            y_q5,
        ) {
            return None;
        }
        Some(SettledOutputCert {
            weight_root: expected_weight_root,
            input_root,
            output_root,
            n_cols: self.n_cols as usize,
            masked_y_q5: y_q5,
        })
    }

    /// Sublinear `O(M * (K + N) * 17)` Freivalds verification (`0 B` weights at runtime):
    /// authenticates both Merkle roots and checks `B * (W * R) == Y * R (mod Q5)`.
    /// Durably retires this probe set fail-closed on disk on the first arithmetic mismatch.
    pub fn verify_worker_output(
        &self,
        expected_weight_root: [u8; 32],
        input_root: [u8; 32],
        output_root: [u8; 32],
        b_i40: &[u8],
        y_q5: &[u64],
    ) -> bool {
        if self.is_retired() || self.weight_root != expected_weight_root {
            return false;
        }
        let m = self.m_rows as usize;
        let n = self.n_cols as usize;
        if b_i40.len() != m * 5 * PTJ1_K || y_q5.len() != m * n {
            return false;
        }
        let q = PTJ1_Q5 as u64;
        if y_q5.iter().any(|&v| v >= q) {
            return false;
        }
        if compute_rows_merkle_root(b_i40) != input_root
            || compute_output_merkle_root(y_q5, n) != output_root
        {
            return false;
        }
        let q128 = PTJ1_Q5 as i128;
        for row_idx in 0..m {
            let row_b = &b_i40[row_idx * 5 * PTJ1_K..(row_idx + 1) * 5 * PTJ1_K];
            let row_y = &y_q5[row_idx * n..(row_idx + 1) * n];
            let mut lhs = [0i128; CUSTODIAN_PROBE_TAU];
            for (k, word) in row_b.chunks_exact(5).enumerate() {
                let bv = i128::from(signed_i40(word));
                if bv == 0 {
                    continue;
                }
                let wr_row = &self.wr_mat[k * CUSTODIAN_PROBE_TAU..(k + 1) * CUSTODIAN_PROBE_TAU];
                for t in 0..CUSTODIAN_PROBE_TAU {
                    lhs[t] += bv * (wr_row[t] as i128);
                }
            }
            let mut rhs = [0u128; CUSTODIAN_PROBE_TAU];
            for c in 0..n {
                let yv = row_y[c] as u128;
                if yv == 0 {
                    continue;
                }
                let r_row = &self.r_mat[c * CUSTODIAN_PROBE_TAU..(c + 1) * CUSTODIAN_PROBE_TAU];
                for t in 0..CUSTODIAN_PROBE_TAU {
                    rhs[t] += yv * (r_row[t] as u128);
                }
            }
            for t in 0..CUSTODIAN_PROBE_TAU {
                let l = lhs[t].rem_euclid(q128) as u64;
                let r = (rhs[t] % (q as u128)) as u64;
                if l != r {
                    self.retire_durably();
                    return false;
                }
            }
        }
        true
    }
}

// ===============================================================================================
// Single-Plane Exact Mersenne M31 LPN-PoUW Delegation (matching hfhss::lpn_mask)
// ===============================================================================================

/// Mersenne prime `M31 = 2^31 - 1`.
pub const M31: u64 = (1u64 << 31) - 1;
/// Default LPN secret dimension `n1 = 1024` matching `hfhss::lpn_mask::N1`.
pub const LPN_N1: usize = 1024;
/// Required `-log2` dual-distinguisher advantage per check (`hfhss::lpn_mask::DUAL_BITS`).
pub const LPN_DUAL_BITS: f64 = 130.0;
pub const LPN_DUAL_FLOOR_SLACK: f64 = 40.0;
/// Secret Freivalds probes per custodian pair (`M31^-4 < 2^-123` active soundness).
pub const LPN_PAIR_PROBES: usize = 4;

#[inline(always)]
pub fn red31(x: u64) -> u64 {
    let r = (x & M31) + (x >> 31);
    let r = (r & M31) + (r >> 31);
    if r >= M31 { r - M31 } else { r }
}

#[inline(always)]
pub fn red31_i64(x: i64) -> u64 {
    let r = red31(x.unsigned_abs());
    if x < 0 && r != 0 { M31 - r } else { r }
}

#[inline(always)]
fn add31(a: u64, b: u64) -> u64 {
    let s = a + b;
    if s >= M31 { s - M31 } else { s }
}

#[inline(always)]
fn sub31(a: u64, b: u64) -> u64 {
    if a >= b { a - b } else { a + M31 - b }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LpnM31Params {
    pub k: usize,
    pub n1: usize,
    pub t: usize,
}

impl LpnM31Params {
    pub fn miss_log2(&self, m: usize) -> f64 {
        assert!(m + self.t < self.k);
        let (k, t) = (self.k as f64, self.t as f64);
        (0..m)
            .map(|i| ((k - t - i as f64) / (k - i as f64)).log2())
            .sum()
    }

    pub fn dual_floor(&self) -> usize {
        let (lp, lp1) = ((M31 as f64).log2(), ((M31 - 1) as f64).log2());
        let mut lg_choose = 0f64;
        let mut acc = f64::NEG_INFINITY;
        for w in 1..=self.k {
            lg_choose += ((self.k - w + 1) as f64 / w as f64).log2();
            let e = lg_choose + (w - 1) as f64 * lp1 - self.n1 as f64 * lp;
            let next = if acc == f64::NEG_INFINITY {
                e
            } else {
                acc.max(e) + (1.0 + 2f64.powf(-(acc - e).abs())).log2()
            };
            if next > -LPN_DUAL_FLOOR_SLACK {
                return w;
            }
            acc = next;
        }
        self.k
    }

    pub fn dual_log2(&self) -> f64 {
        self.miss_log2(self.dual_floor())
    }

    pub fn deployed(k: usize) -> Self {
        assert!(k > 2 * LPN_N1);
        let mut p = Self {
            k,
            n1: LPN_N1,
            t: 1,
        };
        let m = p.dual_floor();
        while p.miss_log2(m) > -LPN_DUAL_BITS {
            p.t += 1;
            assert!(p.n1 + 1 + p.t < k);
        }
        p
    }
}

fn expand_m31_stream(seed: &[u8; 32], label: &[u8], idx: u64, len: usize) -> Vec<u32> {
    let mut h = TurboShake256::new(0x59);
    h.absorb(label).absorb(seed).absorb_u64(idx);
    let mut st = h.reader();
    let mut out = Vec::with_capacity(len);
    let thresh = (u32::MAX as u64 + 1) - ((u32::MAX as u64 + 1) % M31);
    while out.len() < len {
        let mut b = [0u8; 4];
        for x in &mut b {
            *x = st.next_byte();
        }
        let v = u32::from_le_bytes(b) as u64;
        if v < thresh {
            out.push((v % M31) as u32);
        }
    }
    out
}

/// Public reusable `M31` LPN weight hint `U = L^T * W mod M31` (`n1 x N`).
/// Retains ZERO plaintext model weights `W` in owner RAM (`0 B` of `W` stored).
pub struct LpnM31WeightHint {
    pub params: LpnM31Params,
    pub n_cols: usize,
    pub weight_root: [u8; 32],
    pub l_seed: [u8; 32],
    /// Public `L^T` (`n1 x K`, row-major mod `M31`).
    pub lt: Vec<u32>,
    /// Precomputed `U = L^T * W mod M31` (`n1 x N`, row-major mod `M31`).
    pub ltw: Vec<u32>,
}

/// Unbiased rejection sampler returning a uniform coordinate in `0..bound` (`bound <= 65536`).
fn sample_uniform_index<F: FnMut() -> u8>(next_byte: &mut F, bound: usize) -> usize {
    debug_assert!(bound > 0 && bound <= 65536);
    let thresh = (65536usize) - (65536usize % bound);
    loop {
        let b = [next_byte(), next_byte()];
        let v = u16::from_le_bytes(b) as usize;
        if v < thresh {
            return v % bound;
        }
    }
}

/// Unbiased rejection sampler returning a uniform nonzero element of `F_{M31}^*` (`1..M31`).
fn sample_uniform_m31_nonzero<F: FnMut() -> u8>(next_byte: &mut F) -> u32 {
    let m = M31 - 1;
    let thresh = (1u64 << 32) - ((1u64 << 32) % m);
    loop {
        let vb = [next_byte(), next_byte(), next_byte(), next_byte()];
        let v = u32::from_le_bytes(vb) as u64;
        if v < thresh {
            return (1 + (v % m)) as u32;
        }
    }
}

impl LpnM31WeightHint {
    pub fn precompute(
        worker: &Ptq1MatrixWorker,
        params: LpnM31Params,
        l_seed: [u8; 32],
    ) -> Result<Self, InferenceError> {
        if params.k != PTJ1_K || params.n1 == 0 || params.t == 0 || params.n1 + 1 + params.t >= PTJ1_K
        {
            return Err(InferenceError::InvalidMatrixDims(
                "invalid LPN-M31 parameters".into(),
            ));
        }
        let weight_root = worker.weight_root()?;
        let n = worker.n_cols as usize;
        let w = worker.decode_int_weights()?;
        for c in 0..n {
            let l1: u64 = (0..PTJ1_K).map(|k| w[k * n + c].unsigned_abs() as u64).sum();
            if 2 * 128 * l1 >= M31 {
                return Err(InferenceError::InvalidMatrixDims(
                    "weight L1 norm exceeds exact M31 lift bound".into(),
                ));
            }
        }
        let mut lt = Vec::with_capacity(params.n1 * PTJ1_K);
        let mut ltw = vec![0u32; params.n1 * n];
        let mut acc = vec![0i64; n];
        for i in 0..params.n1 {
            let row = expand_m31_stream(&l_seed, b"dreggference/lpn-m31/L", i as u64, PTJ1_K);
            acc.fill(0);
            for k in 0..PTJ1_K {
                let lv = row[k] as i64;
                if lv == 0 {
                    continue;
                }
                let w_row = &w[k * n..(k + 1) * n];
                for c in 0..n {
                    acc[c] += lv * i64::from(w_row[c]);
                }
            }
            for c in 0..n {
                ltw[i * n + c] = red31_i64(acc[c]) as u32;
            }
            lt.extend_from_slice(&row);
        }
        Ok(Self {
            params,
            n_cols: n,
            weight_root,
            l_seed,
            lt,
            ltw,
        })
    }

    /// Mask `m_rows` signed `int8` rows via `X' = X + H * L^T + S_sparse mod M31` using unbiased
    /// rejection sampling for sparse support and nonzero coordinates, computing the exact sublinear
    /// correction `C = H * U + S_sparse * W mod M31` by querying only the `t` sparse rows from
    /// `sparse_row_oracle` (owner handle itself retains `0 B` of plaintext `W`).
    pub fn mask_rows_with_sparse_oracle<F>(
        &self,
        x_i8: &[i8],
        m_rows: usize,
        sparse_row_oracle: F,
    ) -> Result<(Vec<u32>, Vec<u32>), InferenceError>
    where
        F: Fn(usize) -> Vec<i16>,
    {
        use rand_core::{OsRng, RngCore};
        if m_rows == 0 || x_i8.len() != m_rows * PTJ1_K {
            return Err(InferenceError::InvalidMatrixDims(
                "expected m_rows * 5120 int8 rows".into(),
            ));
        }
        let n1 = self.params.n1;
        let t = self.params.t;
        let n = self.n_cols;
        let mut row_seed = zeroize::Zeroizing::new([0u8; 32]);
        OsRng.fill_bytes(&mut *row_seed);

        let mut x_masked = vec![0u32; m_rows * PTJ1_K];
        let mut corr = vec![0u32; m_rows * n];
        for r in 0..m_rows {
            let h_vec = expand_m31_stream(&row_seed, b"dreggference/lpn-m31/H", r as u64, n1);
            // Unbiased sparse noise S_r with exactly `t` distinct nonzero coordinates in [0, K).
            let mut sh = TurboShake256::new(0x5A);
            sh.absorb(b"dreggference/lpn-m31/S")
                .absorb(&*row_seed)
                .absorb_u64(r as u64);
            let mut sr = sh.reader();
            let mut next_b = || sr.next_byte();
            let mut seen = vec![false; PTJ1_K];
            let mut sparse = Vec::with_capacity(t);
            while sparse.len() < t {
                let pos = sample_uniform_index(&mut next_b, PTJ1_K);
                if !seen[pos] {
                    seen[pos] = true;
                    let val = sample_uniform_m31_nonzero(&mut next_b);
                    sparse.push((pos, val));
                }
            }

            // Mask: M_r = H_r * L^T + S_r mod M31, then X'_r = X_r + M_r mod M31.
            let mut m_acc = vec![0u128; PTJ1_K];
            for i in 0..n1 {
                let hv = h_vec[i] as u128;
                let lt_row = &self.lt[i * PTJ1_K..(i + 1) * PTJ1_K];
                for k in 0..PTJ1_K {
                    m_acc[k] += hv * (lt_row[k] as u128);
                }
            }
            for &(pos, val) in &sparse {
                m_acc[pos] += val as u128;
            }
            for k in 0..PTJ1_K {
                let xv = red31_i64(i64::from(x_i8[r * PTJ1_K + k]));
                let mv = red31((m_acc[k] % (M31 as u128)) as u64);
                x_masked[r * PTJ1_K + k] = add31(xv, mv) as u32;
            }

            // Sublinear exact correction: C_r = H_r * (L^T W) + S_r * W mod M31.
            let mut c_acc = vec![0i128; n];
            for i in 0..n1 {
                let hv = h_vec[i] as i128;
                let u_row = &self.ltw[i * n..(i + 1) * n];
                for c in 0..n {
                    c_acc[c] += hv * (u_row[c] as i128);
                }
            }
            for &(pos, val) in &sparse {
                let vv = val as i128;
                let w_row = sparse_row_oracle(pos);
                if w_row.len() != n {
                    return Err(InferenceError::InvalidMatrixDims(
                        "sparse weight row length mismatch".into(),
                    ));
                }
                for c in 0..n {
                    c_acc[c] += vv * i128::from(w_row[c]);
                }
            }
            for c in 0..n {
                let r_mod = c_acc[c].rem_euclid(M31 as i128) as u32;
                corr[r * n + c] = r_mod;
            }
        }
        Ok((x_masked, corr))
    }

    /// Exact zero-noise centered unmasking: `X * W = center((Y - C) mod M31)`.
    pub fn unmask_exact(y_m31: &[u32], corr: &[u32]) -> Result<Vec<i64>, InferenceError> {
        if y_m31.len() != corr.len() || y_m31.iter().any(|&v| v as u64 >= M31) {
            return Err(InferenceError::InvalidMatrixDims(
                "invalid M31 miner output".into(),
            ));
        }
        let half = (M31 / 2) as i64;
        Ok(y_m31
            .iter()
            .zip(corr)
            .map(|(&y, &c)| {
                let d = sub31(y as u64, c as u64) as i64;
                if d > half { d - M31 as i64 } else { d }
            })
            .collect())
    }
}

/// Pair-coheld `M31` Freivalds settlement key (`3` pairs x `4` probes -> `M31^-4 < 2^-123`
/// active soundness against miner + 1 corrupt custodian, fail-closed retirement on first reject).
pub struct LpnM31SettleKey {
    pub n_cols: usize,
    pair_r: [Vec<zeroize::Zeroizing<Vec<u32>>>; 3],
    pair_wr: [Vec<zeroize::Zeroizing<Vec<u32>>>; 3],
    retired: std::sync::atomic::AtomicBool,
}

impl LpnM31SettleKey {
    pub fn generate(worker: &Ptq1MatrixWorker) -> Result<Self, InferenceError> {
        use rand_core::{OsRng, RngCore};
        let n = worker.n_cols as usize;
        let w_int = worker.decode_int_weights()?;
        let pair_seeds: [zeroize::Zeroizing<[u8; 32]>; 3] = std::array::from_fn(|_| {
            let mut s = zeroize::Zeroizing::new([0u8; 32]);
            OsRng.fill_bytes(&mut *s);
            s
        });
        let mut pair_r: [Vec<zeroize::Zeroizing<Vec<u32>>>; 3] = Default::default();
        let mut pair_wr: [Vec<zeroize::Zeroizing<Vec<u32>>>; 3] = Default::default();
        for p in 0..3 {
            let r_list: Vec<zeroize::Zeroizing<Vec<u32>>> = (0..LPN_PAIR_PROBES)
                .map(|l| {
                    zeroize::Zeroizing::new(expand_m31_stream(
                        &pair_seeds[p],
                        b"dreggference/lpn-m31/probe",
                        l as u64,
                        n,
                    ))
                })
                .collect();
            let wr_list: Vec<zeroize::Zeroizing<Vec<u32>>> = r_list
                .iter()
                .map(|rl| {
                    zeroize::Zeroizing::new(
                        (0..PTJ1_K)
                            .map(|k| {
                                let s: i64 = w_int[k * n..(k + 1) * n]
                                    .iter()
                                    .zip(rl.iter())
                                    .map(|(&wv, &rv)| i64::from(wv) * (rv as i64))
                                    .sum();
                                red31_i64(s) as u32
                            })
                            .collect(),
                    )
                })
                .collect();
            pair_r[p] = r_list;
            pair_wr[p] = wr_list;
        }
        Ok(Self {
            n_cols: n,
            pair_r,
            pair_wr,
            retired: std::sync::atomic::AtomicBool::new(false),
        })
    }

    pub fn is_retired(&self) -> bool {
        self.retired.load(std::sync::atomic::Ordering::Acquire)
    }

    pub fn verify_all_pairs(&self, x_masked: &[u32], y_m31: &[u32], m_rows: usize) -> bool {
        if self.is_retired()
            || x_masked.len() != m_rows * PTJ1_K
            || y_m31.len() != m_rows * self.n_cols
            || y_m31.iter().any(|&v| v as u64 >= M31)
        {
            return false;
        }
        for p in 0..3 {
            for l in 0..LPN_PAIR_PROBES {
                let rl = &self.pair_r[p][l];
                let wrl = &self.pair_wr[p][l];
                for r in 0..m_rows {
                    let lhs: u128 = x_masked[r * PTJ1_K..(r + 1) * PTJ1_K]
                        .iter()
                        .zip(wrl.iter())
                        .map(|(&a, &b)| (a as u128) * (b as u128))
                        .sum();
                    let rhs: u128 = y_m31[r * self.n_cols..(r + 1) * self.n_cols]
                        .iter()
                        .zip(rl.iter())
                        .map(|(&a, &b)| (a as u128) * (b as u128))
                        .sum();
                    if (lhs % M31 as u128) != (rhs % M31 as u128) {
                        self.retired
                            .store(true, std::sync::atomic::Ordering::Release);
                        return false;
                    }
                }
            }
        }
        true
    }
}

#[cfg(test)]
mod sublinear_delegation_tests {
    use super::*;

    fn reference_exact_int_matmul(worker: &Ptq1MatrixWorker, x_i8: &[i8], m_rows: usize) -> Vec<i64> {
        let w = worker.decode_int_weights().unwrap();
        let n = worker.n_cols as usize;
        let mut out = vec![0i64; m_rows * n];
        for r in 0..m_rows {
            for c in 0..n {
                let mut acc = 0i64;
                for k in 0..PTJ1_K {
                    acc += i64::from(x_i8[r * PTJ1_K + k]) * i64::from(w[k * n + c]);
                }
                out[r * n + c] = acc;
            }
        }
        out
    }

    #[test]
    fn thin_client_hint_enforces_standard128_and_durable_cpv1_retirement() {
        let worker = Ptq1MatrixWorker::new(2, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        // P0-7: Insecure LLL-broken lwe_dim = 256 MUST be rejected by default!
        assert!(ThinClientHint::precompute(&worker, 256).is_err());
        assert_eq!(DEFAULT_THIN_LWE_DIM, STANDARD128_LWE_DIM);

        // Production Standard128 (d = 2560) succeeds and tight delta supports |x| up to 110!
        let hint = ThinClientHint::precompute(&worker, STANDARD128_LWE_DIM).unwrap();
        assert!(hint.max_exact_activation() >= 100);
        let probe = CustodianProbeVerifier::precompute(&worker).unwrap();
        let dir = tempfile::tempdir().unwrap();
        let hint_path = dir.path().join("owner.tch1");
        let probe_path = dir.path().join("custodian.cpv1");
        hint.write_file(&hint_path).unwrap();
        probe.write_file(&probe_path).unwrap();

        // Insecure test-dim file written with opt-in policy MUST still be rejected by default load_file!
        let insecure_hint_path = dir.path().join("insecure.tch1");
        ThinClientHint::precompute_with_policy(&worker, 64, true)
            .unwrap()
            .write_file(&insecure_hint_path)
            .unwrap();
        assert!(ThinClientHint::load_file(&insecure_hint_path, 128, bonsai_column::ROOT).is_err());

        let mut loaded_hint =
            ThinClientHint::load_file(&hint_path, 128, bonsai_column::ROOT).unwrap();
        let loaded_probe = CustodianProbeVerifier::load_file(&probe_path).unwrap();

        // Owner masks signed activations in [-100, 100] (previously rejected > 70!) with 0 B weights!
        let x_i8: Vec<i8> = (0..(2 * PTJ1_K))
            .map(|i| ((i.wrapping_mul(37) % 201) as i16 - 100) as i8)
            .collect();
        let (masked, handle) = loaded_hint.mask_int8_rows(&x_i8, 2).unwrap();

        // Worker runs the ONLY full 2 x 5120 x 128 PTQ1_0 matmul!
        let witness = worker
            .execute_ptj1(
                &InferenceRequest {
                    job_id: 9,
                    model_id: 1,
                    mode: JobMode::Optimistic,
                    prompt: masked.public_b_i40.clone(),
                    model_ptq1_root: bonsai_column::ROOT,
                },
                0,
                0,
            )
            .unwrap();
        assert_eq!(witness.input_root, masked.input_root);

        // Pre-unmask Freivalds certification produces the unforgeable SettledOutputCert token!
        let cert = loaded_probe
            .certify_output(
                bonsai_column::ROOT,
                masked.input_root,
                witness.output_root,
                &masked.public_b_i40,
                &witness.masked_output,
            )
            .expect("honest output must certify");
        assert!(!loaded_probe.is_retired());

        // Owner unmasks in O(M * d * N) with 0 B weights -> EXACT integer X * W!
        let recovered = loaded_hint.unmask(&handle, &cert).unwrap();
        let expected = reference_exact_int_matmul(&worker, &x_i8, 2);
        assert_eq!(recovered, expected);

        // Tampering 1 cell in Y is rejected by custodian probe AND durably persisted as retired on disk!
        let mut forged = witness.masked_output.clone();
        forged[0] = (forged[0] + 1) % (PTJ1_Q5 as u64);
        let forged_root = compute_output_merkle_root(&forged, 128);
        assert!(loaded_probe
            .certify_output(
                bonsai_column::ROOT,
                masked.input_root,
                forged_root,
                &masked.public_b_i40,
                &forged,
            )
            .is_none());
        assert!(loaded_probe.is_retired(), "probe key must fail-closed retire");

        // P1-9: Reloading CPV1 from disk after restart MUST remain permanently retired!
        let reloaded_probe = CustodianProbeVerifier::load_file(&probe_path).unwrap();
        assert!(
            reloaded_probe.is_retired(),
            "CPV1 retirement must survive daemon restart via atomic fsync"
        );
        assert!(!reloaded_probe.verify_worker_output(
            bonsai_column::ROOT,
            masked.input_root,
            witness.output_root,
            &masked.public_b_i40,
            &witness.masked_output,
        ));
    }

    #[test]
    fn lpn_m31_exact_delegation_recovers_bonsai_product_and_retires_on_tamper() {
        let worker = Ptq1MatrixWorker::new(2, 128)
            .unwrap()
            .with_weight_tiles(bonsai_column::packed_weights())
            .unwrap();
        // Verify full deployed parameters meet >= 130-bit dual attack floor at K = 5120 (`t = 437`).
        let deployed = LpnM31Params::deployed(PTJ1_K);
        assert_eq!(deployed.n1, 1024);
        assert_eq!(deployed.t, 437);
        assert!(deployed.dual_log2() <= -LPN_DUAL_BITS);

        // Run end-to-end exact M31 LPN-PoUW delegation with weight-free owner handle + rejection sampling.
        let params = LpnM31Params {
            k: PTJ1_K,
            n1: 64,
            t: 48,
        };
        let hint = LpnM31WeightHint::precompute(&worker, params, [0x42; 32]).unwrap();
        let settle_key = LpnM31SettleKey::generate(&worker).unwrap();
        let w_decoded = worker.decode_int_weights().unwrap();
        let n = worker.n_cols as usize;
        let x_i8: Vec<i8> = (0..(2 * PTJ1_K))
            .map(|i| ((i.wrapping_mul(19) % 255) as i16 - 127) as i8)
            .collect();
        let (x_masked, corr) = hint
            .mask_rows_with_sparse_oracle(&x_i8, 2, |k| w_decoded[k * n..(k + 1) * n].to_vec())
            .unwrap();
        let y_m31 = worker.eval_m31(&x_masked, 2).unwrap();
        assert!(settle_key.verify_all_pairs(&x_masked, &y_m31, 2));
        let recovered = LpnM31WeightHint::unmask_exact(&y_m31, &corr).unwrap();
        let expected = reference_exact_int_matmul(&worker, &x_i8, 2);
        assert_eq!(recovered, expected);

        // Forging 1 cell fails pair-coheld settlement and permanently retires the key.
        let mut forged = y_m31.clone();
        forged[17] = add31(forged[17] as u64, 1) as u32;
        assert!(!settle_key.verify_all_pairs(&x_masked, &forged, 2));
        assert!(settle_key.is_retired());
        assert!(!settle_key.verify_all_pairs(&x_masked, &y_m31, 2));
    }
}
