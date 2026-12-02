// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Pluggable confidential inference backends for `dreggference-node` pool workers:
//! 1. [`Ptq1LocalEngine`]: fast deterministic local `PTQ1_0` ternary tile engine over
//!    `dreggference-wire::pouw` primitives (`ptq1_0_trit`, `GF(p)` tile matmul, Merkle root),
//!    with optional `Ring71 + OuterLab` proof payloads for `EagerPqVfhe` mode.
//! 2. [`SubprocessBridgeBackend`]: real subprocess bridge invoking `llama-dark-pouw` / `hfhss`
//!    or any user-supplied local inference executable.

use std::io::Write;
use std::path::PathBuf;
use std::process::{Command, Stdio};

use dreggference_wire::keccak::TurboShake256;
use dreggference_wire::outer_lab::outer_lab_statement_digest;
use dreggference_wire::pouw::{
    decode_ptq1_block_mod_p, node_hash, ptq1_block_leaf_hash, Prime, PRIMES18, PTQ1_BLOCK_BYTES,
    TILE,
};
use dreggference_wire::protocol::{JobMode, MAX_INLINE_PAYLOAD};
use thiserror::Error;

use crate::crypto::RESPONSE_ENVELOPE_OVERHEAD;

#[derive(Debug, Error)]
pub enum InferenceError {
    #[error("inference backend I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("inference subprocess exited with status {status}: {stderr}")]
    SubprocessFailed { status: i32, stderr: String },
    #[error("missing EagerPqVfhe proof fixture/provider for model {0}")]
    MissingVfheProof(u64),
    #[error("inference output too large for inline Solana payload ({len} > {max})")]
    OutputTooLarge { len: usize, max: usize },
}

/// Request delivered to an [`InferenceBackend`] after 3-custodian threshold prompt decryption.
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
    /// Real `Ring71 + OuterLab` (`OuterLabStatement || raw proof`) bytes when `mode == EagerPqVfhe`.
    pub vfhe_proof_bytes: Option<Vec<u8>>,
}

pub trait InferenceBackend: Send + Sync {
    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError>;
}

/// Fast deterministic `PTQ1_0` ternary tile inference engine for localnet, CI, and CPU pools.
///
/// Synthesizes a deterministic `128 x 128` `PTQ1_0` ternary weight tile keyed by
/// `(model_id, model_ptq1_root)`, decodes it through the canonical `ptq1_0_trit` /
/// `decode_ptq1_block_mod_p` path over `GF(251)`, multiplies the prompt embedding vector
/// modulo `251`, and derives a deterministic Merkle `settled_root` binding both input and
/// output tiles.
#[derive(Clone, Debug, Default)]
pub struct Ptq1LocalEngine {
    /// Optional real `Ring71 + OuterLab` proof bytes (e.g. `ring71_outer_lab_r1.bin` or `r2.bin`)
    /// streamed on-chain in `EagerPqVfhe` mode.
    pub vfhe_proof_fixture: Option<Vec<u8>>,
    /// Optional response prefix to distinguish custom worker profiles.
    pub worker_label: String,
}

impl Ptq1LocalEngine {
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

    /// Deterministically execute one `128 x 128` `PTQ1_0` matvec over `GF(251)` and return
    /// `(tile_output_digest, settled_root)`.
    pub fn run_ptq1_tile(model_id: u64, model_root: &[u8; 32], prompt: &[u8]) -> ([u8; 32], [u8; 32]) {
        let mut h = TurboShake256::new(0x51);
        h.absorb(b"dreggference/ptq1-tile-weights/v1")
            .absorb_u64(model_id)
            .absorb(model_root);
        let mut st = h.reader();

        let mut blocks = vec![0u8; TILE * PTQ1_BLOCK_BYTES];
        for b in &mut blocks {
            *b = st.next_byte();
        }
        let mut scales = vec![1i8; TILE];
        for s in &mut scales {
            let v = (st.next_byte() % 7) as i8 + 1;
            *s = if st.next_byte() & 1 == 0 { v } else { -v };
        }

        let prime = Prime::new(PRIMES18[0]); // GF(251)
        let w_mat = decode_ptq1_block_mod_p(&blocks, &scales, &prime);

        // Embed prompt bytes into a 128-lane GF(251) activation vector.
        let mut x = [0u8; TILE];
        let mut px = TurboShake256::new(0x52);
        px.absorb(b"dreggference/prompt-embed/v1").absorb(prompt);
        let mut pst = px.reader();
        for lane in &mut x {
            *lane = pst.next_mod(prime.p) as u8;
        }

        // Compute y = W * x mod 251.
        let mut y = [0u8; TILE];
        for row in 0..TILE {
            let mut acc = 0u32;
            let row_slice = &w_mat[row * TILE..(row + 1) * TILE];
            for col in 0..TILE {
                acc += (row_slice[col] as u32) * (x[col] as u32);
            }
            y[row] = prime.red(acc) as u8;
        }

        let weight_leaf = ptq1_block_leaf_hash(0, 0, &blocks, &scales);
        let mut y_hash = TurboShake256::new(0x53);
        y_hash
            .absorb(b"dreggference/ptq1-out/v1")
            .absorb_u64(model_id)
            .absorb(&y);
        let out_digest = y_hash.digest32();
        let settled_root = node_hash(&weight_leaf, &out_digest);
        (out_digest, settled_root)
    }
}

impl InferenceBackend for Ptq1LocalEngine {
    fn infer(&self, req: &InferenceRequest) -> Result<InferenceOutput, InferenceError> {
        let (out_digest, settled_root) =
            Self::run_ptq1_tile(req.model_id, &req.model_ptq1_root, &req.prompt);

        let prompt_preview = String::from_utf8_lossy(&req.prompt);
        let short_prompt: String = prompt_preview.chars().take(120).collect();
        let hex_tag: String = out_digest[..6].iter().map(|b| format!("{b:02x}")).collect();
        let label = if self.worker_label.is_empty() {
            "ptq1-local"
        } else {
            &self.worker_label
        };

        let mut completion = format!(
            "[{label} model={} job={}] ptq1_gf251={hex_tag} | response to: \"{short_prompt}\"",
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
        // so on-chain VerifyRing71Step enforces cryptographic statement binding (AUDIT-3).
        let final_settled_root = match &vfhe_proof_bytes {
            Some(pf) => outer_lab_statement_digest(pf).unwrap_or(settled_root),
            None => settled_root,
        };

        Ok(InferenceOutput {
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
        })
    }
}

/// Invocation mode for [`SubprocessBridgeBackend`].
#[derive(Clone, Debug)]
pub enum SubprocessMode {
    /// Generic stdio bridge: passes prompt bytes on `stdin` and reads completion from `stdout`.
    Stdio,
    /// Native `llama-dark-pouw` (`llama-completion` / `llama-cli`) bridge: passes
    /// `-m <gguf> -p <prompt> -n <max_tokens> -no-cnv --no-display-prompt --log-disable --no-warmup`
    /// and optional `libdark-pouw-hook.so` (`DPW_SCHEME`, `DPW_LAYERS`, `DPW_SEED`).
    LlamaDarkPouw {
        max_tokens: u32,
        hook_lib: Option<PathBuf>,
        dpw_scheme: Option<String>,
        dpw_layers: Option<String>,
    },
}

/// Real subprocess inference bridge for `llama-dark-pouw` (`llama-completion` / `llama-cli`)
/// or `hfhss` confidential inference binaries.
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
        let use_stdin = match &self.mode {
            SubprocessMode::Stdio => true,
            SubprocessMode::LlamaDarkPouw {
                max_tokens,
                hook_lib,
                dpw_scheme,
                dpw_layers,
            } => {
                let prompt_str = String::from_utf8_lossy(&req.prompt);
                cmd.arg("-p")
                    .arg(prompt_str.as_ref())
                    .arg("-n")
                    .arg(max_tokens.to_string())
                    .arg("-no-cnv")
                    .arg("--no-display-prompt")
                    .arg("--log-disable")
                    .arg("--no-warmup");
                let seed_hex: String = req.model_ptq1_root[..8]
                    .iter()
                    .map(|b| format!("{b:02x}"))
                    .collect();
                cmd.env("DPW_SEED", format!("{}:{seed_hex}", req.job_id));
                if let Some(ref scheme) = dpw_scheme {
                    cmd.env("DPW_SCHEME", scheme);
                }
                if let Some(ref layers) = dpw_layers {
                    cmd.env("DPW_LAYERS", layers);
                }
                if let Some(ref hook) = hook_lib {
                    #[cfg(target_os = "macos")]
                    cmd.env("DYLD_INSERT_LIBRARIES", hook);
                    #[cfg(not(target_os = "macos"))]
                    cmd.env("LD_PRELOAD", hook);
                }
                false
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
            cmd.env(k, v);
        }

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

        let max_pt = MAX_INLINE_PAYLOAD - RESPONSE_ENVELOPE_OVERHEAD;
        let mut completion = output.stdout;
        while completion.last().is_some_and(|&b| b == b'\n' || b == b'\r') {
            completion.pop();
        }
        if completion.len() > max_pt {
            completion.truncate(max_pt);
        }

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
            completion,
            settled_root: final_settled_root,
            vfhe_proof_bytes,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn ptq1_local_engine_is_deterministic_and_sensitive_to_prompt() {
        let eng = Ptq1LocalEngine::new("unit-test-worker");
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
    }
}
