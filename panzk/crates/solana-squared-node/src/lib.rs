// SPDX-License-Identifier: AGPL-3.0-or-later
//! Production networked `SolanaSquared` nodes, crash-safe `fsync` Write-Ahead Log,
//! pluggable Solana JSON-RPC / `LiteSVM` L1 adapter, and zero-Kubernetes deployment CLI.
//!
//! Architecture:
//! * [`wal`]: crash-safe append-only disk WAL with `fsync` and torn-tail truncation recovery, ensuring
//!   restarted Sequencers and Committee members never equivocate or leak excluded `pqtr-sched` ticket seeds;
//! * [`config`]: TOML manifests (`network.toml`, per-role `*.toml`, bare-metal `cluster.toml`), `0600` key I/O,
//!   and `Solana² Cipherclerk` `/network` descriptors;
//! * [`wire`]: canonical binary & JSON wire codecs for peer consensus, mempool orders, horizontal prover queues,
//!   watchtower gossip, and Cipherclerk / Web Desk light-client endpoints;
//! * [`book`]: what a locked batch does to the ledger, as one function that the sequencer and every member compute;
//! * [`core`]: pure deterministic event-driven `NodeCore` state machine executing identically inside real
//!   `tokio`/`hyper` network daemons and discrete-event async-network chaos tests;
//! * [`l1`]: pluggable L1 backend speaking standard Solana JSON-RPC against `solana-test-validator`, Solana Devnet,
//!   `emberdancer`, or an embedded multi-client `LiteSVM` HTTP RPC server running real `solana_squared_sbf.so`;
//! * [`net`]: HTTP/JSON-RPC + WebSocket transport server & peer driver;
//! * [`onion`]: wallets' requests through two relays, sealed to the node, and the gateway that a wallet's machine runs for them;
//! * [`bootstrap`]: opens a network's vault on a real cluster;
//! * [`deploy`] & [`cli`]: zero-Kubernetes `keygen`, multi-process `localnet up|status|down`, and hardened
//!   `systemd` + SSH/rsync bare-metal rollout manifests.

pub mod book;
pub mod bootstrap;
pub mod cli;
pub mod config;
pub mod core;
pub mod deploy;
pub mod journey;
pub mod l1;
pub mod net;
pub mod onion;
pub mod wal;
pub mod wire;
