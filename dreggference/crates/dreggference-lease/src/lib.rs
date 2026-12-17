// SPDX-License-Identifier: Apache-2.0 OR MIT
//! Local R1 lease host. The trusted wallet arms an offer before dispatch.
//! The operator can later exercise its one retained choice without a wallet.
//! Live inference, the model verifier and the lease store are separate roles.
pub mod authority;
pub mod capture;
mod decision;
pub mod eth;
mod host;
pub mod program;
pub mod sponsor;
pub use host::{execute, inspect, reconcile, setup, suspend, unconditional, Operation, Permit};
