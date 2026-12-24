// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lean's verifiers and circuits, compiled, on their known answers: the PIOP verifier and the hiding one, the binary commitment's with its byte format, and the AES-128-GCM circuits, each on
//! what it has to accept and on altered cases that it has to refuse. The answers are in the Lean modules that `dsig-kats` (`dsig-v2/lean`) is made of, written by this crate's `piop_verifier_kat` and
//! `piop_zk_verifier_kat` and by `dsig-binfield`; `DSIG_KATS` names the program.

use std::process::Command;

/// The parts that `dsig-kats` has, by how the names of their checks begin.
const PARTS: [&str; 5] = ["kat_PiopKat_", "kat_PiopZkKat_", "kat_BinPcsVerifyKat_", "kat_UniformZkByteVerifyKat_", "kat_Aes128Gcm"];

#[test]
#[ignore = "needs the Lean program `dsig-kats` in $DSIG_KATS, and some minutes"]
fn leans_verifiers_give_the_known_answers() {
    let program = std::env::var_os("DSIG_KATS").expect("DSIG_KATS: `lake build dsig-kats` in dsig-v2/lean writes .lake/build/bin/dsig-kats");
    let out = Command::new(&program).output().unwrap_or_else(|e| panic!("{}: {e}", program.display()));
    let said = String::from_utf8_lossy(&out.stdout);
    println!("{said}{}", String::from_utf8_lossy(&out.stderr));
    let failed: Vec<_> = said.lines().filter(|l| l.starts_with("FAIL ")).collect();
    assert!(out.status.success() && failed.is_empty(), "{:?}: {failed:?}", out.status);
    for part in PARTS {
        assert!(said.lines().any(|l| l.strip_prefix("PASS ").is_some_and(|l| l.starts_with(part))), "no check of {part}");
    }
}
