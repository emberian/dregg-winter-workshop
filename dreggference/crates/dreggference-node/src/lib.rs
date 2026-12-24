// SPDX-License-Identifier: AGPL-3.0-or-later
//! `dreggference-node`: Real HTTP/TCP confidential Ternary Bonsai 2.5 (`PTQ1_0` GGUF) inference
//! node, `Everyday80` 58-bit `StreamReinsPIRe` client, post-quantum `DRGTAB01` `PayWord` escrow
//! sessions (the only payment path: every answer is paid in `DTIK0001` ticks released after it
//! verified, and settled by `CLAIM_PQ_TAB_TICKS`), `Dispute58` / `Ed448` slashing evidence, and
//! Solana JSON-RPC drivers (the in-process LiteSVM harness is behind the `litesvm-harness` feature).

pub mod admissibility;
pub mod binwire;
pub mod blind_relay_pay;
pub mod bonsai_engine;
pub mod chain;
pub mod channel;
pub mod cli_total;
mod connections;
pub mod court_watcher;
mod defense_journal;
mod tab_journal;
pub mod dsketch;
pub mod dpw_packed_gpu;
pub mod gguf_import;
pub mod helius;
pub mod http_node;
pub mod inference;
pub mod inference_funding;
pub mod market_authority;
pub mod market_network;
pub mod mtp_conveyor;
pub mod network;
pub mod onion_transport;
pub mod open_agent;
pub mod operator_enrolment;
pub mod operator_keys;
pub mod paid_service;
pub mod paychannel;
pub mod pool5_events;
pub mod preflight;
pub mod protocol_lab;
pub mod receipt_pq;
pub mod row_bucket;
pub mod service_offer;
pub mod settlement;
#[cfg(unix)]
pub mod signer_daemon;
pub mod sketch_pir;
pub mod slot_clock;
pub mod stream_dispute;
pub mod stream_failover;
pub mod tool_desk;
pub mod verifiable_math;
pub mod verified_receipt;
pub mod worker_discovery;
pub mod worker_ed448;
pub mod worker_signer;

pub use operator_keys::{
    derive_operator_keys, derive_operator_keys_from_file, derive_operator_keys_from_keypair,
    OperatorKeys,
};

use thiserror::Error;

#[derive(Debug, Error)]
pub enum NodeError {
    #[error("chain error: {0}")]
    Chain(#[from] chain::ChainError),
    #[error("inference error: {0}")]
    Inference(#[from] inference::InferenceError),
    #[error("tab error: {0}")]
    Tab(#[from] channel::PqTabSessionError),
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
