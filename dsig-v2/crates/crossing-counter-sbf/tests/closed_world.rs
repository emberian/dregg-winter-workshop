// SPDX-License-Identifier: AGPL-3.0-or-later
//! `closed-world-adversary` of `veil`: the vault program that Lean writes, run by the Lean semantics of Solana among people who send anything (`ClosedWorld.AdversarialVault`). `CLOSED_WORLD_ADVERSARY` names it.

fn ends_well(mode: &str) {
    let exe = std::env::var("CLOSED_WORLD_ADVERSARY").expect("CLOSED_WORLD_ADVERSARY names the program: `lake build closed-world-adversary` in veil");
    let token = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so");
    let out = std::process::Command::new(&exe).args([token, mode]).output().unwrap_or_else(|e| panic!("{exe}: {e}"));
    print!("{}", String::from_utf8_lossy(&out.stdout));
    assert!(out.status.success(), "{mode}: {}", String::from_utf8_lossy(&out.stderr));
}

/// Every instruction with any two of its accounts one, with each of a thief's in the place of each, and with its lamports at every edge.
#[test]
#[ignore = "needs the program that lake builds"]
fn whatever_is_sent_nobody_else_has_less() {
    ends_well("sweep");
}

/// The same finds what is wrong with the program when one of its checks is taken out, for nineteen of them, and with a vault that was opened without an end.
#[test]
#[ignore = "needs the program that lake builds"]
fn a_check_that_is_missing_is_found() {
    ends_well("faults");
}
