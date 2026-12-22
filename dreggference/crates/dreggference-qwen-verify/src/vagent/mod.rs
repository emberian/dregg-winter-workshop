// SPDX-License-Identifier: AGPL-3.0-or-later
//! `VAGENT01`: an agent turn whose text is committed, redacted and parsed, with one layer audited.
//!
//! What a verified bundle establishes: the clean text is the canonical redaction of the committed
//! raw text; it holds none of the secret patterns (proved without the raw text in the public form);
//! it parses under the 139-rule LL(1) JSON grammar to the stated tree; and one of the 18
//! gated-DeltaNet layers, chosen by hashing the committed layer boundaries, was computed correctly
//! over the 64-token prefill.
//!
//! It does not establish that the model produced the text. The other 23 layers, the output head and
//! every decoding step are not proved: one wrong gated-DeltaNet layer is audited with probability
//! 1/18 per attempt, and attempts are free. The proofs are over a 124-bit field with 32-byte digests.
//! `claim` therefore never reports a validity class for a bundle; the 24-layer receipt is the
//! evidence for an inference claim.

mod absent;
mod ext4;
mod gkr;
mod layer;
mod params;
mod pcs;
mod turn;

pub use turn::{
    verify_public_redacted_vagent01_bytes, verify_vagent01_bytes_pinned,
    VerifiableAgentTurnReceipt, VerifiableAgentTurnStmt,
};
