// SPDX-License-Identifier: AGPL-3.0-or-later
//! The nodes of a SolanaSquared network, and the program that makes and runs one.
//!
//! * [`core`]: a node of any role as a state machine without I/O; [`book`]: what a locked batch does to the ledger; [`wal`]: the log it goes by after a restart;
//! * [`net`]: its HTTP and WebSocket; [`wire`]: the encodings; [`onion`]: wallets' requests through two relays; [`slots`]: orders sealed to a slot; [`health`]: readiness and metrics;
//! * [`terms`]: the committees of a vault one after another, [`handover`]: the end of a member's epoch, [`durable`]: records that no stop loses;
//! * [`l1`]: the vault on Solana, over JSON-RPC or in this process; [`l1_proof`]: its check of a proof, here; [`prove`]: provers outside the network;
//! * [`purse`]: what the operator settles for nothing;
//! * [`config`], [`cli`], [`deploy`]: configurations, keys, networks on one machine, `systemd` units; [`ops`]: what an operator does by hand;
//! * [`front`]: what strangers reach of a network, and the web app; [`faucet`]: test lamports for them;
//! * [`credentials`]: a demo issuer, a faucet and a poll that take a credential once, and the door before a gated pool;
//! * [`bootstrap`]: a vault opened on a real cluster; [`journey`]: what a user does, checked on a network that runs.

pub mod agent;
pub mod book;
pub mod bounty;
pub mod bootstrap;
pub mod cli;
mod confine;
pub mod config;
pub mod core;
pub mod credentials;
pub mod deploy;
pub mod durable;
pub mod faucet;
pub mod front;
pub mod handover;
pub mod health;
pub mod journey;
pub mod keystore;
pub mod l1;
pub mod l1_proof;
pub mod l1_shown;
pub mod net;
pub mod ops;
pub mod onion;
pub mod prove;
pub mod purse;
pub mod slots;
pub mod terms;
pub mod wal;
pub mod wire;
