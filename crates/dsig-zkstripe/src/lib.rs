//! `dsig-zkstripe`: notarized receipts for a three-hop agent call tree.
//!
//! An agent holding only a capability token asks a `keygate`-style notary to (1) fetch a JSON
//! record from a payments API with a bearer credential the agent never sees, (2) fetch the
//! organisation's dCBOR refund policy, and (3) send a refund or webhook built from the two. The
//! notary injects the credential, relays every exchange over record-framed loopback TCP, commits
//! to the transcripts with salted per-segment leaves, and signs a receipt with a stateful
//! hash-based signature (`dsig-agg` XMSS over WOTS+C). The receipt carries three HVZK proofs over
//! Lean-emitted, pinned descriptors (`Dsig.ZkStripe.CallTree`):
//!
//! * [`json`]: the response parses under the escape-safe JSON `DetVpa` with its PII redacted;
//! * [`policy`]: the manifest is accepted by the policy hedge automaton;
//! * [`exfil`]: no 8-byte chunk of the credential or of any redacted span occurs in the outbound
//!   request.
//!
//! [`datalog`] evaluates the stratified authorization program over the public facts, with
//! `¬ exfiltrate` discharged by the [`exfil`] proof. [`calltree::verify_zkstripe_calltree_receipt`]
//! is the stranger's verifier.
//!
//! **Trust boundary.** The notary is trusted for the authenticity of the transcripts it relays
//! and signs (as a TLS notary is). The proofs make the parse, the policy check and the
//! no-exfiltration check verifiable without the secret or PII bytes; they do not remove trust in
//! the notary's transcripts: the binding between each proof's committed byte columns and the
//! signed segment commitments is the notary's signature, not an in-circuit hash.

#![deny(warnings)]

pub mod calltree;
pub mod capability;
pub mod datalog;
pub mod descriptors;
pub mod exfil;
pub mod json;
pub mod net;
pub mod notary_tunnel;
pub mod policy;
pub mod receipt;
pub mod scenario;

pub use calltree::{PublicAction, ReceiptError, VerifiedCallTree, verify_zkstripe_calltree_receipt};
pub use capability::{CapToken, Caveat};
pub use descriptors::{CallTreeDescriptors, TrustedPins};
pub use notary_tunnel::{KeygateNotary, NotaryError, Session};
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
