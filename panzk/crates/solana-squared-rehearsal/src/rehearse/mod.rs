// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared rehearse`: a network over several machines, on a validator of its own, up and down by one command.
//!
//! A [`Plan`] says which machines there are and what runs on each. `up` looks at the machines, starts a validator on one of them, deploys the vault's programs, makes the network's keys, opens its
//! vault and starts its nodes, by the same steps that a public network is made by: [`crate::cli::generate_cluster_configs`], [`crate::bootstrap`] and the script of [`crate::deploy`]. `down` stops
//! all of it and leaves nothing.
//!
//! **What is where.** All that a machine has of a rehearsal is under one directory, `<dir>/<name>`, with a file in it that says whose it is ([`MARK`]), and a directory in that for each process
//! ([`crate::deploy::Control`]). So `down` needs the plan and nothing that `up` might not have written: it stops each process by the number in its directory, looks whether one is left that nobody
//! has a number of, and removes the directory. It works after an `up` that failed half-way, and twice.
//!
//! The machine that the command runs on needs `ssh` and `rsync` to every machine of the plan, its own among them. It keeps the keys while the network is there, and the results.

include!("driver.rs");

#[cfg(test)]
mod tests;
