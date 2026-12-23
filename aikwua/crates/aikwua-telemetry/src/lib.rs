//! Hiding zero-knowledge cumulative state-chain proofs of anti-kleptographic post-quantum
//! datacenter telemetry.
//!
//! Each epoch transition `S_{e-1} -> S_e` proves in zero knowledge (`dsig-slab`'s hiding prover, at
//! `Everyday80` by default or `Standard128` for reference) that a meter enrolled under a static ML-DSA-65 registry leaf
//! `(tr, Com(A), t_1)` produced 128 private `(power_i, link_i)` samples satisfying:
//!
//! 1. `Aikwua.Envelope.Within demoParams samples` (every power `<= 200`, no run of `> 4`
//!    consecutive intervals with `link > 64`),
//! 2. monotonic epoch advance `epoch = prev_epoch + 1` with unique anti-rollback `nullifier`,
//! 3. exact cumulative energy and high-link totals within public budgets `max_total_energy` and
//!    `max_total_high_links`, and
//! 4. 2-of-2 anti-kleptographic deterministic attestation binding the private batch commitment to
//!    the host boundary diode's `host_nonce_commit` (`0` subliminal bits).
//!
//! No raw sample byte, batch subtotal, blinding salt, or key preimage appears in public inputs.
//! The circuit is written and proved sound in Lean (`lean/Aikwua/StateChainSlab.lean`,
//! `stateChain_sound`); its hashes are `TurboSHAKE256`.

#![deny(warnings)]

pub mod artifacts;
pub mod batch;
pub mod defense;
pub mod pq_meter;
pub mod state_chain;

pub use state_chain::SecurityTier;
