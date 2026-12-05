//! `dsig-zkstripe`: call-tree receipts with in-circuit `Poseidon2` segment binding.
//!
//! A three-hop agent workflow (1) fetches a JSON record from a payments API with a private bearer
//! credential and redacts PII spans, (2) fetches the organisation's public dCBOR refund policy
//! manifest, and (3) sends an outbound refund or webhook built from the two. A stateful XMSS
//! [`TranscriptSigner`] commits to each public segment with a 32-byte salt and to each private
//! segment (credentials and redacted JSON spans) with a 244-bit hiding width-16 `Poseidon2`
//! [`commit::WordCommitment`], signing the 3-hop transcript header.
//!
//! The receipt carries **two** HVZK proofs over Lean-emitted, pinned descriptors
//! (`Dsig.ZkStripe.CallTree`) plus a deterministic check for Hop 2:
//!
//! * [`json`] (Hop 1, HVZK proof): the response parses under the escape-safe JSON `DetVpa` with
//!   PII spans confined to string bodies, every redacted byte's class verified against `bclass`,
//!   and every redacted span's raw bytes proven in-circuit to hash to its signed
//!   [`commit::WordCommitment`];
//! * [`policy`] (Hop 2, deterministic — zero ZK proof bytes): because the manifest is 100%
//!   public, the verifier checks its pinned digest, decodes canonical RFC 8949 §4.2 dCBOR, and
//!   runs the Lean-emitted `zkPolicyAut` hedge automaton directly;
//! * [`exfil`] (Hop 3, HVZK proof): every guarded secret (Hop-1 credential, Hop-3 credential,
//!   and every Hop-1 redacted span) is proven in-circuit to hash to its exact signed
//!   [`commit::WordCommitment`], and no 8-byte chunk of any guarded secret occurs in the outbound
//!   request.
//!
//! [`datalog`] evaluates the stratified authorization program over the public facts, with
//! `¬ exfiltrate` discharged by the [`exfil`] proof. [`calltree::verify_zkstripe_calltree_receipt`]
//! is the stranger's verifier.
//!
//! **Trust boundary.** The [`TranscriptSigner`] (e.g. a real credential broker or TLS notary) is
//! trusted solely for the authenticity of the transcripts it relays and signs — NOT for honest
//! proof generation. Because private segments are cryptographically bound in-circuit to the
//! signed `WordCommitment`s (and proofs are excluded from the XMSS header), a malicious prover
//! holding a genuine broker-signed transcript cannot substitute secret or PII bytes between the
//! signed transcript and either HVZK proof.

#![deny(warnings)]

pub mod calltree;
pub mod commit;
pub mod datalog;
pub mod descriptors;
pub mod exfil;
pub mod json;
pub mod net;
pub mod policy;
pub mod receipt;
pub mod scenario;

pub use calltree::{
    CallTreeWitness, PrivateOpening, PublicAction, ReceiptError, SignerError, TranscriptSigner, VerifiedCallTree,
    prove_calltree_receipt, verify_zkstripe_calltree_receipt,
};
pub use commit::{CommitSpan, WordCommitment, WordSalt};
pub use descriptors::{CallTreeDescriptors, TrustedPins};
pub use policy::ActionKind;
pub use receipt::Receipt;

use dsig_piop::PiopDescriptor;

/// TurboSHAKE256 domain byte of every hash in this crate (each input starts with a label).
pub const ZKSTRIPE_DOMAIN: u8 = 0x2A;

/// The values of a preprocessed column, as integers.
pub(crate) fn fixed(desc: &PiopDescriptor, table: &str, column: &str) -> Vec<u64> {
    let (_, t) = desc.table(table).expect("descriptor table");
    let (c, _) = t.column(column).expect("descriptor column");
    t.preprocessed_values(c).expect("preprocessed column").iter().map(|v| v.value()).collect()
}
