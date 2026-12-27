// SPDX-License-Identifier: AGPL-3.0-or-later
use std::process::ExitCode;

use clap::{Args as _, Command, CommandFactory as _, FromArgMatches as _};
use solana_squared_node::treasury::praod::{Hunt, hunt};
use solana_squared_node::cli::{NodeDaemonArgs, run_node_daemon_cli};

dsig_field::huge_pages_allocator!();

fn command() -> Command {
    NodeDaemonArgs::command()
        .subcommand_negates_reqs(true)
        .args_conflicts_with_subcommands(true)
        .subcommand(Hunt::augment_args(Command::new("praod-hunt")
            .about("Fold equal payments in 2, 4 or 8 passes and claim their proof bounties")))
}

fn main() -> ExitCode {
    let args = command().get_matches();
    let result = match args.subcommand_matches("praod-hunt") {
        Some(sub) => hunt(Hunt::from_arg_matches(sub).unwrap_or_else(|e| e.exit())),
        None => run_node_daemon_cli(NodeDaemonArgs::from_arg_matches(&args).unwrap_or_else(|e| e.exit())),
    };
    match result {
        Ok(()) => ExitCode::SUCCESS,
        Err(e) => {
            eprintln!("error: {e}");
            ExitCode::FAILURE
        }
    }
}

#[test]
fn praod_hunt_and_node_have_separate_arguments() {
    command().debug_assert();
    let args = command().try_get_matches_from(["node", "praod-hunt", "--network", "net.toml", "--key", "finder.key", "--artifacts", ".", "--once"]).unwrap();
    assert!(Hunt::from_arg_matches(args.subcommand_matches("praod-hunt").unwrap()).is_ok());
    let node = command().try_get_matches_from(["node", "--config", "node.toml"]).unwrap();
    assert!(NodeDaemonArgs::from_arg_matches(&node).is_ok());
    assert!(command().try_get_matches_from(["node"]).is_err());
}
