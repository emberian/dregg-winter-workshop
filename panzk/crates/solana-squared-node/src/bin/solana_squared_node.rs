// SPDX-License-Identifier: AGPL-3.0-or-later
use std::process::ExitCode;

use clap::Parser as _;
use solana_squared_node::cli::{NodeDaemonArgs, run_node_daemon_cli};

dsig_field::huge_pages_allocator!();

fn main() -> ExitCode {
    let args = NodeDaemonArgs::parse();
    match run_node_daemon_cli(args) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}
