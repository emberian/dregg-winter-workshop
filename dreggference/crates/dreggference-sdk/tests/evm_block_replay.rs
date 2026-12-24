// SPDX-License-Identifier: AGPL-3.0-or-later
//! The recorded mainnet blocks, run again by the EVM that the Lean theorems are about (`Jaune`): every transaction has the recorded receipt, and every account and slot that a block touched
//! ends as the block's state root proves it. Lean `Dreggference.Evm.BlockReplay`, which exits with 1 at any difference.

use std::process::{Command, Output};

/// Blocks whose recording has all that they reach.
const WHOLE: [(u64, usize); 2] = [(26651203, 281), (26652316, 373)];
/// A block whose recording lacks accounts and slots that it reads: those it has agree, and what is missing is counted.
const PART: (u64, usize, &str) = (26652317, 200, "reached outside the recording: 74 accounts, 19 slots");

fn replay(block: u64) -> (Output, String) {
    let run = std::env::var_os("EVM_BLOCK_REPLAY").expect("EVM_BLOCK_REPLAY: the executable evm-block-replay of dreggference/lean");
    let dir = format!("{}/../../../consensus/ethcap/mainnet/{block}", std::env::var("CARGO_MANIFEST_DIR").unwrap());
    let out = Command::new(run).arg(&dir).output().unwrap();
    let said = String::from_utf8_lossy(&out.stdout).into_owned();
    println!("{said}{}", String::from_utf8_lossy(&out.stderr));
    (out, said)
}

#[test]
#[ignore = "runs the Lean project's evm-block-replay, which EVM_BLOCK_REPLAY names"]
fn recorded_blocks_run_as_they_ran() {
    for (block, n) in WHOLE {
        let (out, said) = replay(block);
        assert!(out.status.success(), "block {block} differs");
        assert!(said.contains(&format!("receipts: {n} of {n} transactions agree")), "block {block}: its transactions");
    }
    let (block, n, missing) = PART;
    let (_, said) = replay(block);
    assert!(said.contains(&format!("receipts: {n} of {n} transactions agree")) && said.contains(missing), "block {block}");
    let post = said.lines().find_map(|l| l.strip_prefix("post-state: ")).expect("the state after");
    let of: Vec<&str> = post.split_whitespace().collect();
    assert!(of[0] == of[2] && of[6] == of[8], "block {block}: {post}");
}
