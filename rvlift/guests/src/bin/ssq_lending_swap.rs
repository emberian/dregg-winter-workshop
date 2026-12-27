// SPDX-License-Identifier: AGPL-3.0-or-later
//! Flagship stateful multi-user, multi-asset collateralized lending & AMM swap guest binary
//! compiled to `riscv64im-succinct-zkvm-elf` over `rvguests::sdk`.
#![cfg_attr(target_os = "zkvm", no_std, no_main)]

fn run() -> usize {
    rvguests::portfolio_kv_contract::<3, 4>(|ctx, db| {
        rvguests::sdk::lending_swap::apply(&rvguests::sdk::lending_swap::DEMO_CONFIG, ctx, db)
    })
}

rvguests::entry!(run);
