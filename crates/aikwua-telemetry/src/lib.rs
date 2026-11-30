//! A proof that a meter-signed telemetry batch satisfied an envelope.
//!
//! The relation, for a public meter key `Q`, header `h` and sample count `N`: the prover knows
//! samples `s_0 .. s_{N-1}` and a signature `(r, s)` such that
//!
//! 1. `ecdsaP256Verify(Q, SHA-256(h ‖ encode(samples)), (r, s))` holds, and
//! 2. `Aikwua.Envelope.Within demoParams samples` holds.
//!
//! The construction ([`system`]) puts one SHA-256 call (panzk's XOR-AND circuit), dsig's P-256
//! ECDSA descriptor and the envelope automaton's descriptor (`lean/Aikwua/EnvelopeDescriptor.lean`)
//! on one committed bit table of panzk's spine, and connects them by wiring.
//!
//! **Not zero-knowledge.** The spine's commitment and these coprocessors' provers are not hiding
//! (`dsig_spine`: "Zero knowledge. None."), so a proof must be assumed to reveal the samples. What
//! the construction aims at today is soundness: a verifier that accepts has been shown that a batch
//! the key signed is inside the envelope, given the links of the chain that are still open or only
//! tested (README §4.3: the verifier-accepts-implies-`Sat` links upstream, and this crate's wiring).
//! The verifier's API does not take the samples, but the proof leaks them; until the spine's
//! zero-knowledge mode lands, the construction hides nothing.
//!
//! **What is proved and what is tested.** Each coprocessor's descriptor carries a Lean soundness
//! theorem (SHA-256: `sha256_xorand_sound` in panzk; P-256: `p256Ecdsa_sound` in dsig-v2; the
//! envelope: `envDescriptor_sound` here). The wiring between them is written in [`system`] and is
//! tested, not proved, as in panzk-passkey.

#![deny(warnings)]

pub mod artifacts;
pub mod batch;
pub mod system;
