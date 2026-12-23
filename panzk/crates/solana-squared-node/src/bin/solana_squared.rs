// SPDX-License-Identifier: AGPL-3.0-or-later
use std::process::ExitCode;

use clap::Parser as _;
use solana_squared_node::cli::{Cli, run_cli};

dsig_field::huge_pages_allocator!();

fn main() -> ExitCode {
    let cli = Cli::parse();
    match run_cli(cli) {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}
