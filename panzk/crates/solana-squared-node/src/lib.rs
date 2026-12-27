// SPDX-License-Identifier: AGPL-3.0-or-later
//! Node entry points, payment journal and public runtime modules.
pub use solana_squared_runtime::*;
pub use solana_squared_web::front;
pub use solana_squared_rehearsal::rehearse;
/// What the operator owes provers, producers, committee members and void payers on Solana.
/// A batch's credits for the latter three are recorded by address. Like the
/// provers' pay, they accrue only when the settlement frontier passes it.
///
/// A prover's key is an address on Solana, and that is where it is paid: no account of the ledger, and nobody to ask. Its pay is by the work of the proof ([`crate::prover_market::worth`]), at one price that the operator
/// sets ([`crate::config::RoleConfig::prover_lamports`]).
///
/// **A proof earns when L1 has settled its batches by it**, and once: of two provers with one job the first to bring it. So what a settlement costs the operator is known from how many batches it has, before anybody
/// proves ([`crate::prover_market::pool`]), and is shared out to the last lamport among those who made its proofs, whoever they are and however many. Who made what is on the disk until then: neither a restart nor a settlement
/// that lands while this process is away loses it.
///
/// Where [`crate::config::RoleConfig::provers_share_fees`] says so, the part of a batch's fees that is for its proving is shared among them too ([`Event::Collected`]), and is in the same log before anybody has a job of it.
///
/// It is there as a log of what happened to the proofs, one frame for each thing ([`crate::durable::Log`]). A proof that is taken costs the disk its own frame of some
/// seventy bytes, however many proofs wait, and it is durable before its prover is answered. When more than half of the log, and [`SPARE`] frames besides, is about
/// proofs that are settled, the log is written anew with those that wait.
///
/// What is owed is paid from [`LEAST`] on, which opens an address that has nothing yet. A payment is a transaction that is written down
/// before it is sent, and that same transaction is sent again until a block has it or none can: so whatever stops this process, nobody is paid twice, and nobody's pay is forgotten.
/// A payment that L1 does not take is made for half as many the next time, and one to a single prover is left for the others' first: so no prover's account keeps the rest from their pay.
pub mod till {
    include!("till.rs");
    #[cfg(all(test, feature = "litesvm-backend"))]
    mod tests;
}
pub mod l1 {
    pub use solana_squared_runtime::l1::*;
    #[cfg(all(test, feature = "litesvm-backend"))]
    pub(crate) mod tests {
        use super::*;
        use std::path::PathBuf;
        use ed25519_dalek::SigningKey;
        use crate::cli::{KeygenOptions, bootstrap_l1, generate_cluster_configs};
        use crate::config::{L1ExecutionKind, NetworkManifest, load_ed25519_signing_key};
        include!("../../solana-squared-runtime/src/vault_fixture.rs");
    }
}
pub mod cli {
    pub use solana_squared_runtime::cli::*;
    include!("dispatch.rs");
}
pub mod net {
    pub use solana_squared_runtime::net::*;
    use crate::config::{NetworkManifest, RoleConfig};
    include!("daemon.rs");
}
