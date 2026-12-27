// SPDX-License-Identifier: AGPL-3.0-or-later
pub fn run_cli(cli: Cli) -> Result<(), String> {
    dispatch(crate::till::open_payments, crate::rehearse::run, crate::front::run, cli)
}

pub fn run_node_daemon_cli(args: NodeDaemonArgs) -> Result<(), String> {
    run_cli(Cli {
        command: Commands::Node {
            config: args.config,
            role: args.role,
            gpu: args.gpu,
        },
    })
}
