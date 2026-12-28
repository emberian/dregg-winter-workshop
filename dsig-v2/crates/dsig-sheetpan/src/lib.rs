//! `dsig-sheetpan`: single-field `(GF2_64, BinExt, TurboShake12)` proofs over block-wide steps
//! of a conservation-receipt chain or a registered word transition.
//!
//! [`transition::Transition`] uses a caller-selected word system, state
//! ports and block width under the same parent-proof machinery. The
//! public state is four words. The compiled recursive key pins the
//! application, and the proof includes the data needed to extend it.
//!
//! The default receipt relation is authored and proved about in Lean
//! (`Dsig.Spine.SheetpanReceiptSlabEmit`) and pinned as `SLBC` bytes: a receipt extends a chain
//! when its nullifier is strictly above the chain's last, its deadline is not before the chain's
//! anchor era, its asset is the chain's, and the chain's running balance stays exact and
//! non-negative; the chain digest binds all eleven fields (35 words) of the receipt. See
//! [`receipt_step`].
//!
//! * [`step`] is the flat recursive IVC (`[HKKTW26]` PoW grinding, top-`8` Merkle canopy,
//!   optional `SlabOuterLabProof` (`SPA1`) tip compression). Each step folds `64` receipts: the
//!   Lean-emitted slot circuit is the step's SIMD word system and the chain digest runs on the
//!   step's Keccak coprocessor. The recursive verifier around them ([`circuit`]) is still built
//!   in Rust.
//! * [`receipt_step`] also proves a small batch on its own, hiding the receipts, under the
//!   Lean-emitted standalone circuit.
//! * [`nft_step`] welds sorted-gap nullifier-tree insertion ([`sorted_gap_nft`]) to the slot
//!   circuit in one block proof. Tree insertion is not a constraint of the recursive step: each
//!   block proof is verified on its own, and [`block`] ties one to each step. `panzk-zkvm` proves the layerless spine's eternal
//!   nullifier insertions as chains of these blocks (`panzk_zkvm::spine_sheetpan`).
//!
//! * [`block`] is the Spine block: one verifier ([`verify_sheetpan_block`]) for a recursive step,
//!   the tree insertion of the step's `64` nullifiers, and a batch proof discharging every
//!   object receipt of the step under the circuit its `vk_digest` names. The last receipt of each
//!   step is a seal carrying the tree state and the digest of the block's object statements, so
//!   the root a step proof is about commits to both, for every block back to genesis.
//!
//! Under the default key, a [`SheetpanStepProof`] proves the receipt chain from genesis. It does not
//! prove that the object proof a receipt names (`step_proof_tag` under `vk_digest`) verifies,
//! nor that a seal's tree transition is valid: the step circuit binds those words and checks
//! neither. Both are checked per block by [`verify_sheetpan_block`], which is the only verifier
//! under which a receipt cannot enter the chain with an undischarged tag; a verifier with no
//! earlier verified tip replays every block ([`verify_sheetpan_chain`]).
//!
//! That is enforced by type: [`verify_sheetpan_block`] takes and returns a
//! [`VerifiedBlockBundle`], whose fields are private and which only [`VerifiedBlockBundle::genesis`]
//! and the block verifiers make. The next step is sealed only over one
//! ([`prove_sheetpan_block`] refuses a parent step other than the one the bundle verified), and a
//! Spine tip is exported only from one ([`VerifiedBlockBundle::header`],
//! [`export_sheetpan_outerlab_tip`], which verifies the block's object proofs and tree insertion
//! before compressing the step). The bundle's binding is a hash chain over every verified
//! block, its admitted VK root ([`SpineParams::admitted_vk_root`]) included.

#![deny(warnings)]

mod key_weight;
pub mod weight_sink;
pub mod batch_replay;
pub mod block;
pub mod bshout;
pub mod circuit;
pub mod circuit_layout;
pub mod circuit_vm;
pub mod clock_wheel;
pub mod fft_gkr;
pub mod lean_piece;
pub mod link_replay;
pub mod machine_leaf;
pub mod gadgets;
pub mod keccak_gkr;
pub mod nft_step;
pub mod receipt_step;
pub mod ring_frob_gkr;
pub mod sorted_gap_nft;
pub mod stateless_gap;
pub mod step;
pub mod stmt;
pub mod structured;
pub mod transcript_tape;
pub mod transition;
pub mod unified;
pub mod vm;

pub use block::{
    BlockError, FILLER_BUSHEL_ID, MAX_BLOCK_OBJECTS, OBLIGATION_WORDS, ObjectTransition, SEAL_BUSHEL_ID,
    SEAL_LANE, SheetpanSpineBlock, SpineBlockBody, SpineHeader, SpineParams, SpineTip, VerifiedBlockBundle,
    export_sheetpan_outerlab_tip, inner_statements_digest, obligation_context, obligation_tag, prove_block_body,
    prove_sheetpan_block, receipt_obligation_words, sealed_nft_state, spine_genesis_tip, step_proof_digest,
    verify_block_body, verify_sheetpan_block, verify_sheetpan_chain,
};
pub use circuit::{StepError, StepVk, synthesize_step_witness};
pub use clock_wheel::{
    CLOCK_WHEEL_BITS_PER_LEVEL, CLOCK_WHEEL_LEVELS, CLOCK_WHEEL_MERKLE_DEPTH, CLOCK_WHEEL_SLOTS,
    CLOCK_WHEEL_SPAN, CLOCK_WHEEL_TOTAL_SLOTS, ClockWheelCommit, ClockWheelError, ClockWheelItem,
    ClockWheelSlotProof, CoReceiptIntentTimeout, EmergencyRevocationEntry, HierarchicalClockWheel,
    MortalClockWheel, MortalGapBucket, PendingHoleTimeout, TickOutcome, WheelEntry,
    select_wheel_level_and_slot, wheel_level_stride,
};
pub use nft_step::{
    SHEETPAN_NFT_BLOCK_MAGIC, SHEETPAN_NFT_PROTOCOL_LABEL, SheetpanNftBlockProof, SheetpanNftBlockStmt,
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
    SHEETPAN_STEP_OUTERLAB_MAGIC, SHEETPAN_STEP_MAGIC, SheetpanOuterLabTipProof, SheetpanStepProof,
    prove_sheetpan_step, prove_sheetpan_outerlab_tip, prove_sheetpan_step_from_witness, verify_sheetpan_step,
    verify_sheetpan_outerlab_tip,
};
pub use stateless_gap::{
    DELTA_RING_CAPACITY, DeltaRing, DeltaRingEntry, GapBatchDelta, GapSplitRecord, GapWitness,
    MAX_SHARD_PREFIX_BITS, PrefixShardedGapAccumulator, PrefixShardedGapForest,
    StatelessGapAccumulator, StatelessGapError, VerifiedNonMembership, gap_root_48,
    shard_index_for_nf, verify_batch_witness_stateless,
};
pub use stmt::{BATCH_LANE_VARS, BATCH_LANES, STEP_STMT_BYTES, STEP_STMT_WIRE_BYTES, STEP_STMT_WORDS, StepStmt};
