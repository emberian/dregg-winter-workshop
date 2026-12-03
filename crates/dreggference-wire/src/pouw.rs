// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Re-exports the single authoritative `#![no_std]` + `alloc` Dark-PoUW `WinningTileProof`,
//! `PTQ1_0` admissibility, and `DPWT` bundle verifier from `hfhss-wire`.

pub use hfhss_wire::col_dispute::{ptq1_0_trit, ptq1_block_leaf_hash, PTQ1_BLOCK_BYTES, TILE};
pub use hfhss_wire::fp61::{Prime, PRIMES18};
pub use hfhss_wire::keccak::{ds, merkle_verify, node_hash, ticket_value, Digest};
pub use hfhss_wire::pouw::{
    block_admissible, check_block_inadmissible_fast, decode_ptq1_block_mod_p, is_invertible,
    kronecker_ranks, kronecker_unfold_rank, nh_digest, noise_block, off_diag_min_rank,
    ptq1_inadmissible_minor, rank_mod_p, single_ticket, strip_leaf_hash, tile_arith_fits,
    verify_winning_tile, verify_winning_tile_ptq1, verify_winning_tile_registered, DigestMode,
    Dims, Header, NoiseKind, Ptq1WeightOpening, TileDisputeBundle, TileOpeningKind, WeightOpening,
    WinningTileProof, KRON_UNFOLD_MIN_RANK, NH_KEY_WORDS, NH_MSG_WORDS, NH_ROUNDS, NH_TAIL_LEN,
    RANK_SLACK, SUB_R, TICKET_TAIL_LEN, TILE_BUNDLE_MAGIC,
};
