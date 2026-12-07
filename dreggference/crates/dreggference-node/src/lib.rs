// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dreggference-node`: Real HTTP/TCP confidential Ternary Bonsai 2.5 (`PTQ1_0` GGUF) inference
//! node, `Everyday80` 58-bit `StreamReinsPIRe` client, post-quantum `DRGTAB01` `PayWord` tab sessions,
//! `Dispute58` / `Ed448` slashing evidence, and Solana RPC / LiteSVM drivers.

pub mod admissibility;
pub mod binwire;
pub mod bonsai_engine;
pub mod chain;
pub mod channel;
pub mod cli_total;
mod connections;
pub mod dpw_packed_gpu;
pub mod gguf_import;
pub mod http_node;
pub mod inference;
pub mod mtp_conveyor;
pub mod ntt_q;
pub mod passkey;
pub mod stream_dispute;
pub mod stream_failover;
pub mod worker_ed448;

use thiserror::Error;

#[derive(Debug, Error)]
pub enum NodeError {
    #[error("chain error: {0}")]
    Chain(#[from] chain::ChainError),
    #[error("inference error: {0}")]
    Inference(#[from] inference::InferenceError),
    #[error("channel error: {0}")]
    Channel(#[from] channel::ChannelSessionError),
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("HTTP error: {0}")]
    Http(String),
    #[error("serialization error: {0}")]
    Serialization(String),
    #[error("invalid signature: {0}")]
    InvalidSignature(String),
    #[error("dispute error: {0}")]
    Dispute(String),
}
