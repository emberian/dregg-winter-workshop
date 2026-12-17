//! `dsig-calltree`: call-tree receipts with in-circuit `TurboSHAKE256` segment binding.
//!
//! A three-hop agent workflow (1) fetches a JSON record from a payments API with a private bearer
//! credential and redacts PII spans, (2) fetches the organisation's public dCBOR refund policy
//! manifest, and (3) sends the outbound refund or webhook those two determine. A stateful XMSS
//! [`TranscriptSigner`] commits to each public segment with a 32-byte salt and to each private
//! segment (credentials and redacted JSON spans) with a 256-bit hiding `TurboSHAKE256`
//! [`commit::WordCommitment`], signing the 3-hop transcript header.
//!
//! The receipt carries **one** HVZK proof over a Lean-emitted, pinned descriptor
//! (`Dsig.CallTree.CallTree`); Hops 2 and 3 are checked deterministically and add no proof bytes:
//!
//! * [`json`] (Hop 1, HVZK proof): the response parses under the escape-safe JSON `DetVpa` with
//!   PII spans confined to string bodies, every redacted byte's class verified against `bclass`,
//!   and every redacted span's raw bytes proven in-circuit to hash to its signed
//!   [`commit::WordCommitment`];
//! * [`policy`] (Hop 2, deterministic — zero ZK proof bytes): because the manifest is 100%
//!   public, the verifier checks its pinned digest, decodes canonical RFC 8949 §4.2 dCBOR, and
//!   runs the Lean-emitted `zkPolicyAut` hedge automaton directly;
//! * [`synth`] (Hop 3, deterministic — zero ZK proof bytes): the outbound request is computed
//!   from a fixed template per action kind, the clear Hop-1 fields `charge`, `amount` and
//!   `customer`, the Hop-2 manifest and the call id, with the credential only as a private
//!   segment in the `Authorization` header. The verifier recomputes the request and requires the
//!   signed Hop-3 request to equal it byte for byte.
//!
//! [`calltree::authorize`] checks the clauses of Lean's `Dsig.CallTree.Authorization.Authorized`
//! that are about public values (the action kind is allowed, the dispute is open, the signed
//! request is the synthesized one); `authorized_sound` says what they give with the proof.
//! [`calltree::verify_calltree_receipt`] is the stranger's verifier.
//!
//! **What Hop 3 states, and what it does not.** The public bytes of an outbound request that
//! verifies are a deterministic function of (template kind, `charge`, `amount`, `customer`,
//! manifest, call id), so the request carries no information beyond those inputs and the
//! credential in its slot. Whatever the Hop-1 server puts in those three fields does leave, and
//! the receipt says nothing about the credential's bytes beyond the signer's commitment to them,
//! nor about other calls or channels. See [`synth`].
//!
//! **Trust boundary.** The [`TranscriptSigner`] (e.g. a real credential broker or TLS notary) is
//! trusted solely for the authenticity of the transcripts it relays and signs — NOT for honest
//! proof generation. Because redacted spans are cryptographically bound in-circuit to the
//! signed `WordCommitment`s (and the proof is excluded from the XMSS header), a malicious prover
//! holding a genuine broker-signed transcript cannot substitute PII bytes between the signed
//! transcript and the Hop-1 proof, and a signed Hop-3 request that differs from the synthesized
//! one in any byte is refused.

#![deny(warnings)]

pub mod calltree;
pub mod commit;
pub mod descriptors;
pub mod json;
pub mod net;
pub mod notice;
pub mod policy;
pub mod public;
pub mod receipt;
pub mod scenario;
pub mod synth;

pub use calltree::{
    CallTreeWitness, PrivateOpening, PublicAction, ReceiptError, SignerError, TranscriptSigner, VerifiedCallTree,
    prove_calltree_receipt, verify_calltree_receipt,
};
pub use commit::{CommitSpan, WordCommitment, WordSalt};
pub use descriptors::{CallTreeDescriptors, TrustedPins};
pub use policy::ActionKind;
pub use receipt::Receipt;
pub use dsig_agg::xmss::XmssPublicKey;

use dsig_piop::PiopDescriptor;

/// TurboSHAKE256 domain byte of every hash in this crate (each input starts with a label).
pub const CALLTREE_DOMAIN: u8 = 0x2A;

/// The values of a preprocessed column, as integers.
pub(crate) fn fixed(desc: &PiopDescriptor, table: &str, column: &str) -> Vec<u64> {
    let (_, t) = desc.table(table).expect("descriptor table");
    let (c, _) = t.column(column).expect("descriptor column");
    t.preprocessed_values(c).expect("preprocessed column").iter().map(|v| v.value()).collect()
}
