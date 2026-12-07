//! `dsig-recursion`: single-field `(GF2_64, BinExt, TurboShake12)` flat block-wide linear
//! `SpineStep` IVC with `[HKKTW26]` PoW grinding, Top-`8` Merkle Canopy, and optional
//! `SpineAkitaProof` (`SPA1`) chain-tip compression.

#![deny(warnings)]

pub mod bshout;
pub mod circuit;
pub mod circuit_layout;
pub mod circuit_vm;
pub mod fft_gkr;
pub mod gadgets;
pub mod ring_frob_gkr;
pub mod step;
pub mod stmt;
pub mod structured;
pub mod transcript_tape;
pub mod unified;
pub mod vm;

pub use circuit::{StepError, StepVk, synthesize_step_witness};
pub use step::{
    SPINE_STEP_AKITA_MAGIC, SPINE_STEP_MAGIC, SpineStepAkitaTipProof, SpineStepProof,
    prove_spine_step, prove_spine_step_akita_tip, prove_spine_step_from_witness, verify_spine_step,
    verify_spine_step_akita_tip,
};
pub use stmt::{
    BATCH_LANE_VARS, BATCH_LANES, BatchTx, STEP_STMT_BYTES, STEP_STMT_WORDS, StepStmt,
    execute_batch,
};
