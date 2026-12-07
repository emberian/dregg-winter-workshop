// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dregg-onion`: metadata-resistant network transport for anonymous confidential inference and
//! private dead-drop pickup.
//!
//! Three protocol layers compose into a zero-flow-RAM, active-tagging-immune transport plane:
//!
//! - [`hornet`] (**`DRGHOR02`**): 1-RTT cofactor-free Decaf448 (`dregg-id`) Sphinx 3-hop setup issuing
//!   `92 B` `ChaCha20-Poly1305(SV_i)` forwarding segments (`0 B` per-flow relay RAM; relays retain
//!   only rotating `SV_e, SV_{e-1}` = `64 B`), `336 B` `AHDR_fwd` with backward-precomputed RFC 8439
//!   Poly1305 active-tagging immunity, chained unlinkable IVs, per-tick `slot_token_id` dedup, and
//!   `336 B` `SURB-AHDR` return onions whose every hop verifies a header MAC over the remaining slots.
//! - [`conveyor`] (**`DRGCONV01`**): Fixed-size cell classes (`4 KiB` droplets/PIR, `40 KiB` 58-bit
//!   `StreamReinsPIRe` queries/responses with `SURB-AHDR` headroom, `64 KiB` session keys), middle-relay
//!   Fisher-Yates cohort batch shuffle (`B ∈ {32, 64, 128}`), cover-frame injection on tamper or idle
//!   slots (`0` drop-timing oracle), sticky-cohort churn guard (`c ≤ 0.05`), and live 3-relay TCP
//!   conveyor transport.
//! - [`coded`] (**`DRGCODE1`**): Zero-retry `k`-of-`n` systematic Cauchy Reed-Solomon (`GF(2^8)`)
//!   striping of one payload across `n = k + m` relay-disjoint circuits in a single tick, with a
//!   per-shard `ChaCha20-Poly1305` tag so drops, mid-path tampering and exit rewrites all become
//!   erasures; any `k` authentic shards reconstruct.
//! - [`stamps`] (**`DRGSTMP1`**): Relay-bound pre-blinded bandwidth stamps
//!   (`"DRGSTMP1/BLIND_BANDWIDTH_STAMP/v1" || epoch_le8 || relay_id_le4 || tier_u8 || nonce_32`),
//!   pure-Rust zero-unsafe CIOS Montgomery Blind RSA-2048 (`e = 65537`, `288 B`, ROS-immune),
//!   Mode A `EpochPass + FS_i` tick-cap, Mode B stateless per-packet stamps, and an exact 128-bit
//!   open-addressed nullifier table (`0` false positives).

#![forbid(unsafe_code)]

pub mod coded;
pub mod conveyor;
pub mod hornet;
pub mod stamps;
