// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Shared audited 3-party active-malicious MPC core (`dark-3pc-core`).
//!
//! Single canonical source of truth imported by `dark-pouw`, `bonsai27b_full_layer0_3proc`,
//! `dark_custodiand`, `dark_attention_3proc`, `sarvam_moe_3proc`, and `rss_weights_3proc`:
//! - [`net`]: bounded-frame 3-custodian [`Mesh`] over same-host `UnixStream` or, via [`net::tcp`], cross-host
//!   TCP (ML-KEM-1024 + X448 key exchange, pinned hybrid Ed448 + ML-DSA-87 seat identities, ChaCha20-Poly1305
//!   frames); canonical `< P61` / `< M61` `Result`-returning decoders, AES-128-CTR [`Stream`], and `fault-injection` CLI gating.
//! - [`mpc`]: active-malicious 3PC [`Party`], [`Au`], [`ring::AuthRing`], [`ring::Fp61`],
//!   [`ring::Fm61`], [`ring::Zm`], [`ring::ZmExt2`], [`rnsgates::Au2Ext`], PRG-padded zero tests,
//!   wrap-free two-plane `rns_trunc`, `Ext2`-challenged `rnsspline`, symmetric-PRG CNF `pcgcorr`,
//!   and secret-weight `rss`.
//! - [`ops`]: verified 3PC nonlinearities (`RMSNorm`, `SiLU`, `SwiGLU`, `GeGLU`, `SoftMax`).
//! - [`rep`] / [`rep_r`]: 2-of-3 replicated matrix products with Freivalds verification.
//! - [`par`]: shared zero-dependency work-sharing thread pool.

pub mod mpc;
pub mod net;
pub mod ops;
pub mod par;
pub mod rep;
pub mod rep_r;

pub use dark_nonlin::rns_trunc;
pub use mpc::fliop::{fliop_soundness_error_log2, FlIopBatchAccumulator, FlIopVerifyStats};
pub use mpc::ring::{ext2, Arith, AuthRing, Aw, AwExt2, Fm61, Fp61, Plane, Ring, Zm, ZmExt2, ZmExt2Mac};
pub use mpc::rnsgates::{Au2, Au2Ext};
pub use mpc::rnsspline::PointCheck;
pub use mpc::{AbortKind, Au, Checks, MpcError, Party, SplineSpec, STAT_BITS, TAMPER_DELTA};
pub use net::{Link, Mesh, StageStat, Stream, Traffic, WireError, MAX_FRAME};
