// SPDX-License-Identifier: AGPL-3.0-or-later
use clap::Parser;
use solana_squared_node::crosschain_solver::service::{Args, run};

dsig_field::huge_pages_allocator!();

fn main() -> std::process::ExitCode {
    match run(Args::parse()) {
        Ok(()) => std::process::ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("{e}");
            std::process::ExitCode::FAILURE
        }
    }
}
