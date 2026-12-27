// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ergonomic `no_std` Rust smart-contract SDK over Solana²'s proved depth-64 full-key sparse
//! Merkle KV and multi-asset `RightsTx` portfolio verifier (`ssq_rvcfg_portfolio_kv_leg_v1`).

pub mod context;
pub mod hash;
pub mod lending_swap;
pub mod storage;

pub use context::{Context, DELTA_WORDS, HEADER_SUFFIX_WORDS, MAX_DELTAS_LIMIT, PLACE_WORDS, PortfolioDelta, TxMode};
pub use hash::{KV_DEPTH, PORTFOLIO_BUNDLE_TAG, PORTFOLIO_KEY_TAG, WRAP_TAG, Word256, ZERO};
pub use storage::{
    Address, CallerCell, ContractError, GuestKv, KeyCodec, KvStorage, MAX_SLOTS_LIMIT, ROW_WORDS,
    StorageCell, StorageMap, ValueCodec, ns_id,
};

/// Registration marker embedded in loaded ELF `.rodata` for `--rvcfg-portfolio-kv-leg`.
/// Mutually exclusive with v1 `"SSQKV-CALLER-v01"` and plain `--rvcfg-{,port-}leg`.
pub const PORTFOLIO_KV_MARKER: [u8; 16] = *b"SSQKV-PORTFOL-01";
