// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Shared harness of the full-system acceptance suite: a JSON-RPC endpoint over `LiteSVM`
//! (`rpc_bridge`), one deployment of the compiled programs with a bonded operator (`cluster`),
//! and a HELLO-only `DPW1` peer for client gates that must refuse before any worker I/O
//! (`dpw_hello`).
//!
//! Tier 2 suites on the same harness: `court_defense` (packed batch court defense from the
//! defense journal, and a panicking defense under the running watcher), `pool_atomic` (the real
//! `qsag` treasury spend paired with the real pool deposit) and `blind_onion` (a paid session
//! through a `DRGBLND1` tunnel, claimed on chain).

mod blind_onion;
pub mod cluster;
mod court_defense;
mod enrolment;
pub mod dpw_hello;
mod pool_atomic;
mod registry;
pub mod rpc_bridge;
