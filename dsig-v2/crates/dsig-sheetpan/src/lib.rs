//! `dsig-sheetpan`: single-field `(GF2_64, BinExt, TurboShake12)` flat block-wide linear
//! `SheetpanStep` IVC with `[HKKTW26]` PoW grinding, Top-`8` Merkle Canopy, and optional
//! `SlabAkitaProof` (`SPA1`) chain-tip compression.

#![deny(warnings)]

pub mod bshout;
pub mod circuit;
pub mod circuit_layout;
pub mod circuit_vm;
pub mod fft_gkr;
pub mod gadgets;
pub mod nft_step;
pub mod ring_frob_gkr;
pub mod step;
pub mod stmt;
pub mod structured;
pub mod transcript_tape;
pub mod unified;
pub mod vm;

pub use circuit::{StepError, StepVk, synthesize_step_witness};
pub use nft_step::{
    SHEETPAN_NFT_PROTOCOL_LABEL, SheetpanNftBlockProof, SheetpanNftBlockStmt,
    apply_and_prove_sheetpan_nft_block, build_sheetpan_nft_txs, prove_sheetpan_nft_block,
    verify_sheetpan_nft_block, verify_sheetpan_nft_chain,
};
pub use step::{
    SHEETPAN_STEP_AKITA_MAGIC, SHEETPAN_STEP_MAGIC, SheetpanAkitaTipProof, SheetpanStepProof,
    prove_sheetpan_step, prove_sheetpan_akita_tip, prove_sheetpan_step_from_witness, verify_sheetpan_step,
    verify_sheetpan_akita_tip,
};
pub use stmt::{
    BATCH_LANE_VARS, BATCH_LANES, BatchTx, STEP_STMT_BYTES, STEP_STMT_WORDS, StepStmt,
    execute_batch,
};
