// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dreggference-node`: Permissionless off-chain pool worker, 3-custodian daemon, and user client
//! for `dreggference` on Solana (`LiteSVM`, localnet `solana-test-validator`, and Solana Devnet).

pub mod admissibility;
pub mod chain;
pub mod channel;
mod connections;
pub mod crypto;
pub mod custodian;
pub mod custody_mesh;
pub mod hrw;
pub mod inference;
pub mod peer_net;
pub mod user;
pub mod wan_pipeline;
pub mod worker;

use thiserror::Error;

#[derive(Debug, Error)]
pub enum NodeError {
    #[error("conflicting packet for an occupied slot")]
    ConflictingPacket,
    #[error("chain error: {0}")]
    Chain(#[from] chain::ChainError),
    #[error("crypto error: {0}")]
    Crypto(#[from] crypto::CryptoError),
    #[error("inference error: {0}")]
    Inference(#[from] inference::InferenceError),
    #[error("I/O error: {0}")]
    Io(#[from] std::io::Error),
    #[error("serialization error: {0}")]
    Serialization(String),
    #[error("invalid signature: {0}")]
    InvalidSignature(String),
    #[error("insufficient active custodians in registry: need >= 3, found {0}")]
    InsufficientCustodians(usize),
    #[error("encrypted payload too large for inline Solana account ({len} > {max})")]
    PayloadTooLarge { len: usize, max: usize },
    #[error("job {0} not found on-chain")]
    JobNotFound(u64),
    #[error("timed out polling for response to job {0}")]
    PollTimeout(u64),
    #[error("invalid payment mint for settlement helper")]
    InvalidPaymentMint,
    #[error("erasure engine error: {0}")]
    Erasure(String),
    #[error("dispute error: {0}")]
    Dispute(String),
    #[error("Ring71 + OuterLab verification did not reach Verified for job {0}")]
    VfheNotConverged(u64),
}
