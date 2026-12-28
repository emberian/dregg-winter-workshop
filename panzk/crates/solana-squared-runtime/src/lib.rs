// SPDX-License-Identifier: AGPL-3.0-or-later
//! The nodes of a SolanaSquared network, and the program that makes and runs one.
//!
//! * [`core`]: a node of any role as a state machine without I/O; [`book`]: what a locked batch does to the ledger; [`again`]: a batch made again, and a state in parts; [`wal`]: the log it goes by after a restart;
//! * [`net`]: its HTTP and WebSocket; [`wire`]: the encodings; [`onion`]: wallets' requests through two relays; [`slots`]: orders sealed to a slot; [`health`]: readiness and metrics;
//! * [`inclusion`]: what the members have the sequencer take in;
//! * [`names`]: the directory of handles in the ledger; [`names_desk`]: looking one up without saying which;
//! * [`quorum_seat`]: the one-time keys of a committee whose word a proof carries to the vault;
//! * [`terms`]: the committees of a vault one after another, [`handover`]: the end of a member's epoch, [`durable`]: records that no stop loses;
//! * [`l1`]: the vault on Solana, over JSON-RPC or in this process; [`l1_proof`]: its check of a proof, here; [`prove`]: provers outside the network, and [`till`]: what they are paid;
//! * [`vault_program`]: the program that the vault runs on, Lean's where that is enough;
//! * [`purse`]: what the operator settles for nothing, and [`sweep`]: what its keys still have when a network is over, all of it to one address;
//! * [`config`], [`cli`], [`deploy`]: configurations, keys, networks on one machine, `systemd` units; [`ops`]: what an operator does by hand; [`keys`]: which keys there are, and whether each is as it has to be;
//! * [`markets`]: a pool with concentrated liquidity, order books, and a hall where orders on baskets of goods meet;
//! * [`front`]: what strangers reach of a network, and the web app; [`faucet`]: test lamports for them;
//! * [`chains`]: the chains beside its ledger that a network follows, [`chain_heads`]: what makes a block of one final, and [`chain_relayer`]: who brings that;
//! * [`watch`]: what is true of a network for as long as it runs, held against what it shows;
//! * [`follow`]: a light client for somebody outside, of whatever serves the network's batches;
//! * [`explorer`]: an index of a network's batches and of all that L1 has of them, for the web app's explorer;
//! * [`child`]: ledgers that settle in this one;
//! * [`layers`]: a process on which a visitor tries what goes on between ledgers;
//! * [`doors`]: what the ledger takes a credential for: the faucet and a poll, once each, and a pass for a transaction; [`credentials`]: an issuer for tests;
//! * [`rehearse`]: a network over several machines on a validator of its own, up and down by one command;
//! * [`bootstrap`]: a vault opened on a real cluster; [`journey`]: what a user does, checked on a network that runs.

pub mod again;
pub mod agent;
pub mod anchor;
pub mod book;
pub mod agile;
pub mod bounty;
pub mod treasury;
pub mod bounty_hunter_service;
pub mod bill;
pub mod bootstrap;
pub mod beacon;
pub mod below;
pub mod chain_heads;
pub mod chain_relayer;
pub mod chains;
pub mod child;
pub mod ledger;
pub mod claims;
pub mod cohort_feeds;
pub mod cli;
#[cfg(test)]
#[path = "../../solana-squared-web/src/confinement.rs"]
mod confine;
pub mod config;
pub mod core;
pub mod credentials;
pub mod crosschain_solver;
pub mod demo_seed;
pub mod flow_claim;
pub mod flow_member;
pub mod deploy;
pub mod placement;
pub mod doors;
pub mod durable;
pub mod dark_portfolio_rotation;
pub mod da;
/// The last state of a frozen network, for whoever leaves it without a node.
pub mod exit_file;
pub mod explorer;
pub mod faucet;
pub mod follow;
pub mod forced_windows;
pub mod front;
pub mod handover;
pub mod health;
pub mod holder;
pub mod honest_cores;
pub mod quorum_seat;
pub mod inclusion;
pub mod inputs;
pub mod journey;
pub(crate) mod kernel_bounty_proved;
pub mod keys;
pub mod keystore;
pub mod l1;
mod l1_snapshot;
pub mod l1_proof;
pub mod l1_shown;
pub mod names;
pub mod note_history;
pub mod names_desk;
pub mod markets;
pub mod layers;
pub mod liveness;
pub mod net;
pub mod ops;
pub mod onion;
pub mod outcomes;
pub mod peers;
pub mod prove;
pub mod message_cli;
pub mod program_cli;
mod programs;
pub use solana_squared_prover_market::prover_market;
pub mod prover_journal;
pub mod purse;
#[cfg(feature = "liars")]
pub mod liar;
pub mod refill;
pub mod rehearse_config;
// The CLI tests dispatch the very same runner as the node executable.
#[cfg(test)]
#[path = "../../solana-squared-rehearsal/src/rehearse/driver.rs"]
mod rehearse;
pub mod sbpf_proved;
pub mod seats;
pub mod slots;
pub mod solana_program_cli;
pub mod stateless_validator;
pub mod studio_desk;
pub mod sweep;
pub mod terms;
pub mod tibe;
pub mod tickets;
// Other unit tests use the actual journal with the in-process vault.
#[cfg(test)]
#[path = "../../solana-squared-node/src/till.rs"]
mod till;
mod upstream;
pub mod vault_program;
pub mod wal;
pub mod watch;
pub mod wire;

/// Of which commit this program is, as whoever built it said (`SSQ_COMMIT`).
pub const BUILD: &str = match (option_env!("SSQ_COMMIT"), cfg!(feature = "liars")) {
    (_, true) => LIAR,
    (Some(commit), _) => commit,
    (None, _) => "a build that names no commit",
};
/// What a build says of itself whose node can lie. No commit is beside it, so nobody takes it for that commit's.
pub const LIAR: &str = "a build with the feature `liars`, for rehearsals alone";

#[cfg(test)]
#[path = "../../seeded.rs"]
mod seeded;
#[cfg(test)]
mod durable_properties;
