// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Shared harness of the full-system acceptance suite: a JSON-RPC endpoint over `LiteSVM`
//! (`rpc_bridge`), one deployment of the compiled programs with a bonded operator (`cluster`),
//! and a HELLO-only `DPW1` peer for client gates that must refuse before any worker I/O
//! (`dpw_hello`).

pub mod cluster;
pub mod dpw_hello;
pub mod rpc_bridge;
