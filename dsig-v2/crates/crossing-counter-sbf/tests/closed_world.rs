// SPDX-License-Identifier: AGPL-3.0-or-later
//! The vault program that Lean writes, run by the Lean semantics of Solana.
//! `CLOSED_WORLD_ADVERSARY` and `CLOSED_WORLD_ENDS` name the corresponding Veil executables.

fn adversary(mode: &str) -> std::process::Output {
    let exe = std::env::var("CLOSED_WORLD_ADVERSARY").expect("CLOSED_WORLD_ADVERSARY names the program: `lake build closed-world-adversary` in veil");
    let token = concat!(env!("CARGO_MANIFEST_DIR"), "/../../../solana-lift/programs/spl_token.so");
    std::process::Command::new(&exe).args([token, mode]).output().unwrap_or_else(|e| panic!("{exe}: {e}"))
}

fn ends_well(mode: &str) {
    let out = adversary(mode);
    print!("{}", String::from_utf8_lossy(&out.stdout));
    assert!(out.status.success(), "{mode}: {}", String::from_utf8_lossy(&out.stderr));
}

#[test]
#[ignore = "needs the program that lake builds"]
fn census_reports_build_errors_and_continues() {
    let out = adversary("census:999998,999999");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    let stdout = String::from_utf8(out.stdout).unwrap();
    let mut rows = stdout.lines();
    for n in ["999998", "999999"] {
        let fields: Vec<_> = rows.next().unwrap().split('\t').collect();
        assert_eq!(fields.len(), 4, "{stdout}");
        assert_eq!(&fields[..2], &[n, "error"]);
        assert!(fields[2].parse::<u64>().is_ok());
        assert_eq!(fields[3], format!("no check has the number {n}"));
    }
    assert!(rows.next().is_none());

    let out = adversary("sweep:999999");
    assert_eq!(out.status.code(), Some(2), "{out:?}");
    assert!(String::from_utf8_lossy(&out.stderr).contains("no check has the number 999999"));
    assert!(out.stdout.is_empty());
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

/// Veil must visit the wait-only successors to find the expired call as well as the opened call.
#[test]
#[ignore = "needs closed-world-ends and the emitted vault handlers"]
fn sealed_entry_opens_or_expires() {
    let exe = std::env::var("CLOSED_WORLD_ENDS").expect("build closed-world-ends in veil and set CLOSED_WORLD_ENDS");
    let program = concat!(env!("CARGO_MANIFEST_DIR"), "/artifacts/vault_handlers.so");
    let out = std::process::Command::new(&exe).args([program, "clock"]).output().unwrap_or_else(|e| panic!("{exe}: {e}"));
    print!("{}", String::from_utf8_lossy(&out.stdout));
    assert!(out.status.success(), "clock: {}", String::from_utf8_lossy(&out.stderr));
}
