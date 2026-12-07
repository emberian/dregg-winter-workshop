// SPDX-License-Identifier: Apache-2.0 OR MIT
//! `dregg-onion`: metadata-resistant network transport for anonymous confidential inference and
//! private dead-drop pickup.
//!
//! Three protocol layers compose into a zero-flow-RAM, mid-path tamper-resistant transport plane:
//!
//! - [`hornet`] (**`DRGHOR02`**): 1-RTT cofactor-free Decaf448 (`dregg-id`) Sphinx 3-hop setup issuing
//!   `76 B` `ChaCha20-Poly1305(SV_i)` forwarding segments (`0 B` per-flow relay RAM; relays retain
//!   only rotating `SV_e, SV_{e-1}` = `64 B`) with independent forward/backward hop keys, `504 B`
//!   `AHDR_fwd` with freshly re-sealed per-tick ephemeral Decaf448 `FS_wire` headers (`148 B`/hop),
//!   backward-precomputed RFC 8439 Poly1305 active-tagging rejection, chained unlinkable IVs,
//!   per-tick PRF dedup tokens, end-to-end `worker_key` forward payload encryption, and `504 B`
//!   `SURB-AHDR` return onions whose every hop verifies a header MAC over the remaining slots.
//! - [`conveyor`] (**`DRGCONV01`**): Fixed-size cell classes (`4 KiB` droplets/PIR, `40 KiB` 58-bit
//!   `StreamReinsPIRe` queries/responses with `SURB-AHDR` headroom, `64 KiB` session keys),
//!   `worker_key`-encrypted single-circuit pacing ([`conveyor::EpochLockedPacer`]), middle-relay
//!   Fisher-Yates cohort batch shuffle (`B ∈ {32, 64, 128}`), standard-Sphinx opaque cover-frame
//!   substitution on tamper or idle slots (constant batch volume against passive/mid-path faults;
//!   see [`conveyor`] docs for the active `(R_1, R_3)` drop / `n - 1` threat boundary),
//!   sticky-cohort churn guard (`c ≤ 0.05`), and a loopback 3-relay TCP test conveyor harness.
//! - [`coded`] (**`DRGCODE1`**): Zero-retry `k`-of-`n` systematic Cauchy Reed-Solomon (`GF(2^8)`)
//!   striping of one payload across `n = k + m` relay-disjoint circuits in a single tick, padded to
//!   full fixed cell width with QUIC-style header protection and per-shard `ChaCha20-Poly1305` tags
//!   so drops, mid-path tampering and exit rewrites all become erasures and exit relays see neither
//!   payload length nor cross-circuit stripe links; any `k` authentic shards reconstruct.
//! - [`stamps`] (**`DRGSTMP1`**): Relay-bound pre-blinded bandwidth stamps
//!   (`"DRGSTMP1/BLIND_BANDWIDTH_STAMP/v1" || epoch_le8 || relay_id_le4 || tier_u8 || nonce_32`),
//!   pure-Rust zero-unsafe CIOS Montgomery Blind RSA-2048 (`e = 65537`, `288 B`, ROS-immune, with
//!   base-blinded CRT signing and RFC 9474 §4.3 post-sign fault verification), Mode A `EpochPass + FS_i`
//!   tick-cap (with `authorized_ticks` cryptographically bound inside `"DRGSTMP1/EPOCH_PASS/v1"`),
//!   Mode B stateless per-packet stamps, and an exact collision-free 256-bit open-addressed nullifier
//!   table (`0` false positives).

#![forbid(unsafe_code)]

pub mod coded;
pub mod conveyor;
pub mod hornet;
pub mod stamps;
