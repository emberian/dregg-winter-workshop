// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(target_os = "zkvm", no_std, no_main)]

fn run() -> usize {
    rvguests::kv_contract::<2>(rvguests::timelock::split_move)
}

rvguests::entry!(run);
