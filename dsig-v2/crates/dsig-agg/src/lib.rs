//! Standalone signature, capability-envelope, and post-quantum batch coprocessor layer of `dsig-v2`:
//!
//! * [`sphincs`]: byte-exact 515-permutation `Keccak-256` SLH-DSA + WOTS+C post-quantum signatures
//!   with traced permutation state recording (`verify_traced`).
//! * [`threshold`]: semi-honest 2-of-3 replicated XOR-shared bitsliced `Keccak-f[1600]` signing at
//!   the secret cut (`SecretCut`), producing signatures byte-identical to single-signer `sign`.
//! * [`envelope`]: native `dsig` wide-anchored capability and dependency envelopes (`BoundEnvelope`,
//!   L0 caller-supplied `VkDigest` and 400-bit commitment anchor).
//! * [`batch`]: binary-tower `Keccak-f[1600]` GKR + 1-bit-per-bit `TurboSHAKE256` `BinPcs` batch
//!   prover/verifier over traced post-quantum signature batches (e.g. 500 signatures = 257,500
//!   permutations).
//! * [`xmss`]: stateful WOTS+C + height-8 Merkle XMSS on the `leanSPHINCS` hash and parameters.
//! * [`leanxmss`]: leanXMSS verification (two height-16 layers of WOTS+C, byte-compatible with the
//!   reference) and its aggregation into one wired `Keccak-GKR` + `BinPcs` proof.
//! * [`symphony_tick`]: one committed `Keccak-GKR` + `BinPcs` opening folding several signature
//!   envelopes, and the ring-switch discharge of `dsig-piop` Keccak obligations.
//! * [`quasi`]: QUASI quorum attestation (`[96, 32]` Reed-Solomon over `GF(2^8)`, `d`-symbol one-time
//!   shares) and its folding into one wired tick proof.
//! * [`wiring`]: the sponge data flow between committed `Keccak-f[1600]` permutations (chains,
//!   multi-block absorbs, digest copies, expected roots) as one sumcheck claim on the boundary table.
//! * [`guardrail_envelope`]: stateful capability and risk envelopes: `TurboSHAKE256` state
//!   commitments under an XMSS-notarized accumulator, zero-knowledge per-turn transition proofs
//!   of the Lean circuit `Dsig.Emit.GuardrailSlab.turnCircuit`, and rollback slashing.

#![deny(warnings)]

pub mod batch;
pub mod envelope;
pub mod guardrail_envelope;
#[cfg(not(target_arch = "wasm32"))]
pub mod jorts_tick;
pub mod leanxmss;
pub mod qax;
pub mod qrom_agg;
pub mod quasi;
pub mod sphincs;
#[cfg(not(target_arch = "wasm32"))]
pub mod step_tick;
mod stages;
pub mod symphony_tick;
pub mod threshold;
pub mod wiring;
pub mod xmss;
