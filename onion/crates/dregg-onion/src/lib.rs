// SPDX-License-Identifier: AGPL-3.0-or-later
//! `dregg-onion`: post-quantum metadata-resistant network transport for anonymous confidential
//! inference and private dead-drop pickup.
//!
//! Four protocol layers compose into a zero-flow-RAM, mid-path tamper-resistant transport plane:
//!
//! - [`hornet`] (**`DRGHOR03`**): 1-RTT post-quantum hybrid `ML-KEM-768 + Decaf448` (`dregg-id`)
//!   3-hop setup with epoch-rotated forward-secret relay onion keys, issuing `76 B`
//!   `ChaCha20-Poly1305(SV_i)` forwarding segments (`0 B` per-flow relay RAM; relays retain only
//!   rotating `SV_e, SV_{e-1}` = `64 B` symmetric state + current/grace epoch onion keypairs),
//!   independent forward/backward hop keys, `3,648 B` `AHDR_fwd` with freshly re-sealed per-tick
//!   ephemeral FIPS 203 `ML-KEM-768` `FS_wire` headers (`1,196 B`/hop gated by `O(1)` symmetric
//!   pre-screen cookies), backward-precomputed RFC 8439 Poly1305 active-tagging rejection, chained
//!   unlinkable IVs, per-tick PRF dedup tokens, hybrid PQ `worker_key` E2E encryption,
//!   stateless `3,840 B` `SURB-AHDR` return onions (`3,892 B` [`hornet::SurbEnvelope`]), and
//!   compact fixed-class stateful routing with `PreauthTable`-cached sealed segments (`132 B`
//!   [`hornet::CompactForwardPacket`] headers + triangular affine-compiled `POLYVAL`
//!   [`hornet::AffineSurbEnvelope`] return tickets at `180 B` 1-MAC / `276 B` 2-MAC with `108 B` /
//!   `156 B` reply headers and zero per-packet `ML-KEM-768` operations).
//! - [`conveyor`] (**`DRGCONV01`**): Fixed-size cell classes (`4 KiB` droplets/PIR, `40 KiB` 58-bit
//!   `StreamReinsPIRe` queries/responses with PQ `SURB-AHDR` headroom, `64 KiB` session keys,
//!   `512 KiB` stateless PQ-ZK stamped dead-drop cells), `worker_key`-encrypted single-circuit
//!   pacing ([`conveyor::EpochLockedPacer`]), middle-relay Fisher-Yates cohort batch shuffle
//!   (`B ∈ {32, 64, 128}`), standard-setup opaque cover-frame substitution with full `EpochPass`
//!   parity at `R_3`, sticky-cohort churn guard (`c ≤ 0.05`), and a loopback 3-relay TCP conveyor.
//! - [`coded`] (**`DRGCODE1`**): Zero-retry `k`-of-`n` systematic Cauchy Reed-Solomon (`GF(2^8)`)
//!   striping of one payload across `n = k + m` relay-disjoint circuits in a single tick, padded to
//!   full fixed cell width with QUIC-style header protection and per-shard `ChaCha20-Poly1305` tags.
//! - [`stamps`] (**`DRGSTMP2`**): 100% post-quantum, ROS-immune, relay-bound unlinkable bandwidth
//!   stamps backed by a Lean 4 single-source `SlabCircuit` (`PanZk.Authmesh.OnionStampSlabEmit`,
//!   depth-16 `TurboSHAKE256` Merkle membership + deterministic nullifier at 128-bit QROM
//!   `CosetBaseFold`) and tier-distinct NIST FIPS 204 `ML-DSA-44` batch-root signatures, with Mode
//!   A `EpochPass`es, Mode B stateless per-packet stamps, and an exact 400-bit nullifier table.
//!   A relay spends a verified stamp as an Authmesh grant: `dregg_authmesh` decides whether it is
//!   for this relay, epoch and tier and covers the ticks asked for.
//! - [`relay_pay`] (**`DRGRPAY1`**): per-hop relay bandwidth metering. The client pays each of
//!   the three relays from an independent `DTIK0001` PayWord chain with no identifier shared
//!   between hops; a relay forwards at most `max_unpaid_cells` cells ahead of payment
//!   ([`conveyor::ConveyorMiddleBatcher::ingest_paid`]) and settles a session with one `108 B`
//!   `DVCH0001` voucher.
//! - [`blind_stream`] (**`DRGBLND1`**): a two-hop stateful tunnel for long sessions that need
//!   neither cover traffic nor stateless relays. One fixed-size hello carries nested hybrid
//!   `ML-KEM-768 + Decaf448` encapsulations: the ingress relay learns the client address and the
//!   egress relay, the egress relay learns the ingress relay and the worker. Data frames cost
//!   `28 B` end-to-end (`ChaCha20-Poly1305`, strict sequence numbers, ratcheted keys), with a
//!   separate ratcheted outer AEAD on the client-ingress link so forwarded frame bytes are unlinkable.
//! - [`descriptor`] (**`DRGRDSC1`**): freshness-bounded relay hybrid KEM keys authenticated by
//!   conjunctive strict Ed448 and FIPS 204 ML-DSA-44 signatures before any encapsulation.

#![forbid(unsafe_code)]

pub mod blind_stream;
pub mod coded;
pub mod conveyor;
pub mod descriptor;
pub mod hornet;
pub mod relay_pay;
pub mod stamps;
