// SPDX-License-Identifier: AGPL-3.0-or-later
//! The nodes of a SolanaSquared network, and the program that makes and runs one.
//!
//! * [`core`]: a node of any role as a state machine without I/O; [`book`]: what a locked batch does to the ledger; [`again`]: a batch made again, and a state in parts; [`wal`]: the log it goes by after a restart;
//! * [`net`]: its HTTP and WebSocket; [`wire`]: the encodings; [`onion`]: wallets' requests through two relays; [`slots`]: orders sealed to a slot; [`health`]: readiness and metrics;
//! * [`names`]: the directory of handles in the ledger; [`names_desk`]: looking one up without saying which;
//! * [`terms`]: the committees of a vault one after another, [`handover`]: the end of a member's epoch, [`durable`]: records that no stop loses;
//! * [`l1`]: the vault on Solana, over JSON-RPC or in this process; [`l1_proof`]: its check of a proof, here; [`prove`]: provers outside the network, and [`till`]: what they are paid;
//! * [`vault_program`]: the program that the vault runs on, Lean's where that is enough;
//! * [`purse`]: what the operator settles for nothing;
//! * [`config`], [`cli`], [`deploy`]: configurations, keys, networks on one machine, `systemd` units; [`ops`]: what an operator does by hand;
//! * [`claims`]: markets whose claims add up: loans nobody is liquidated of, tranches, ranges and forecasts;
//! * [`outcomes`]: what those markets come to, read under the ledger's own roots, so that every node settles them and nobody says a number;
//! * [`markets`]: a pool with concentrated liquidity, order books, and a hall where orders on baskets of goods meet;
//! * [`front`]: what strangers reach of a network, and the web app; [`faucet`]: test lamports for them;
//! * [`follow`]: a light client for somebody outside, of whatever serves the network's batches;
//! * [`explorer`]: an index of a network's batches and of all that L1 has of them, for the web app's explorer;
//! * [`child`]: ledgers that settle in this one;
//! * [`layers`]: a process on which a visitor tries what goes on between ledgers;
//! * [`doors`]: what the ledger takes a credential for, once each: the faucet, a poll, and a gated pool; [`credentials`]: an issuer for tests;
//! * [`bootstrap`]: a vault opened on a real cluster; [`journey`]: what a user does, checked on a network that runs.

pub mod again;
pub mod agent;
pub mod book;
pub mod agile;
pub mod bounty;
pub mod bootstrap;
pub mod below;
pub mod below;
pub mod child;
pub mod ledger;
pub mod cli;
mod confine;
pub mod config;
pub mod core;
pub mod credentials;
pub mod deploy;
pub mod doors;
pub mod durable;
pub mod explorer;
pub mod faucet;
pub mod follow;
pub mod front;
pub mod handover;
pub mod health;
pub mod holder;
pub mod journey;
pub mod keystore;
pub mod l1;
pub mod l1_proof;
pub mod l1_shown;
pub mod names;
pub mod note_history;
pub mod names_desk;
pub mod claims;
pub mod markets;
pub mod layers;
pub mod net;
pub mod ops;
pub mod onion;
pub mod outcomes;
pub mod peers;
pub mod prove;
pub mod purse;
pub mod seats;
pub mod slots;
pub mod studio_desk;
pub mod terms;
pub mod till;
pub mod vault_program;
pub mod wal;
pub mod wire;

/// Of which commit this program is, as whoever built it said (`SSQ_COMMIT`).
pub const BUILD: &str = match option_env!("SSQ_COMMIT") {
    Some(commit) => commit,
    None => "a build that names no commit",
};
