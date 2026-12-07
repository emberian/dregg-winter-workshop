//! `dsig-sheetpan`: single-field `(GF2_64, BinExt, TurboShake12)` proofs over block-wide steps.
//!
//! Two different things live here, and they are not yet joined:
//!
//! * [`receipt_step`] proves real steps: a batch of conservation receipts advancing a receipt
//!   chain, under a circuit authored and proved sound in Lean
//!   (`Dsig.Spine.SheetpanReceiptSlabEmit`) and pinned as `SLBC` bytes. A chain of such steps is
//!   verified one proof per step; there is no recursion.
//! * [`step`] is the flat recursive IVC (`[HKKTW26]` PoW grinding, top-`8` Merkle canopy,
//!   optional `SlabAkitaProof` (`SPA1`) tip compression). The state it folds is the
//!   **synthetic mixer** of [`stmt`]: a fixed AND/rotate/XOR function over a 256-bit state and
//!   64 arbitrary payloads per step. It exercises the recursion machinery and means nothing
//!   else: no receipt, object transition, conservation rule or capability is checked by it.
//!   [`nft_step`] welds sorted-gap nullifier insertion onto the same synthetic mixer.
//!
//! Folding receipt steps inside the recursive proof needs the recursive verifier circuit of
//! [`circuit`] to take the receipt circuit as its step relation. That has not been done.

#![deny(warnings)]

pub mod bshout;
pub mod circuit;
pub mod circuit_layout;
pub mod circuit_vm;
pub mod fft_gkr;
pub mod gadgets;
pub mod nft_step;
pub mod receipt_step;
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
pub use receipt_step::{
    BushelReceipt, RECEIPT_BATCH, RECEIPT_STEP_SLBC, ReceiptChainState, ReceiptStepError,
    ReceiptStepParams, ReceiptStepProof, ReceiptStepStmt, absorb_receipt, prove_bushel_receipt_step,
    receipt_step_circuit, synthesize_receipt_step_witness, verify_bushel_receipt_chain,
    verify_bushel_receipt_step,
};
pub use step::{
    SHEETPAN_STEP_AKITA_MAGIC, SHEETPAN_STEP_MAGIC, SheetpanAkitaTipProof, SheetpanStepProof,
    prove_sheetpan_step, prove_sheetpan_akita_tip, prove_sheetpan_step_from_witness, verify_sheetpan_step,
    verify_sheetpan_akita_tip,
};
pub use stmt::{
    BATCH_LANE_VARS, BATCH_LANES, SyntheticMixerTx, STEP_STMT_BYTES, STEP_STMT_WORDS, StepStmt,
    execute_synthetic_mixer_batch,
};
