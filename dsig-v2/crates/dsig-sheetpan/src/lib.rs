//! `dsig-sheetpan`: single-field `(GF2_64, BinExt, TurboShake12)` proofs over block-wide steps
//! of a conservation-receipt chain.
//!
//! The step relation is one thing, authored and proved about in Lean
//! (`Dsig.Spine.SheetpanReceiptSlabEmit`) and pinned as `SLBC` bytes: a receipt extends a chain
//! when its nullifier is strictly above the chain's last, its deadline is not before the chain's
//! anchor era, its asset is the chain's, and the chain's running balance stays exact and
//! non-negative; the chain digest binds all eleven words of the receipt. See [`receipt_step`].
//!
//! * [`step`] is the flat recursive IVC (`[HKKTW26]` PoW grinding, top-`8` Merkle canopy,
//!   optional `SlabAkitaProof` (`SPA1`) tip compression). Each step folds `64` receipts: the
//!   Lean-emitted slot circuit is the step's SIMD word system and the chain digest runs on the
//!   step's Keccak coprocessor. The recursive verifier around them ([`circuit`]) is still built
//!   in Rust.
//! * [`receipt_step`] also proves a small batch on its own, hiding the receipts, under the
//!   Lean-emitted standalone circuit.
//! * [`nft_step`] welds sorted-gap nullifier-tree insertion to the slot circuit in one block
//!   proof. Those block proofs are verified one by one; tree insertion is not folded into the
//!   recursive step.
//!
//! Not proved anywhere in this crate: that the object step proof a receipt names
//! (`step_proof_tag` under `vk_digest`) verifies. A receipt binds that commitment only.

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
    apply_and_prove_sheetpan_nft_block, prove_sheetpan_nft_block, receipt_block_nullifier,
    verify_sheetpan_nft_block, verify_sheetpan_nft_chain,
};
pub use receipt_step::{
    AbsorbedReceipt, BushelReceipt, RECEIPT_BATCH, RECEIPT_SLOT_SLBC, RECEIPT_STEP_SLBC,
    ReceiptChainParams, ReceiptChainState, ReceiptChainTip, ReceiptStepError, ReceiptStepParams,
    ReceiptStepProof, ReceiptStepStmt, absorb_receipt, execute_receipt_batch,
    prove_bushel_receipt_step, receipt_slot_circuit, receipt_slot_word_system,
    receipt_step_circuit, synthesize_receipt_step_witness, verify_bushel_receipt_chain,
    verify_bushel_receipt_step,
};
pub use step::{
    SHEETPAN_STEP_AKITA_MAGIC, SHEETPAN_STEP_MAGIC, SheetpanAkitaTipProof, SheetpanStepProof,
    prove_sheetpan_step, prove_sheetpan_akita_tip, prove_sheetpan_step_from_witness, verify_sheetpan_step,
    verify_sheetpan_akita_tip,
};
pub use stmt::{BATCH_LANE_VARS, BATCH_LANES, STEP_STMT_BYTES, STEP_STMT_WORDS, StepStmt};
