// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared rehearse run`, whole: a network is made by the steps of a public one, people use it by its front while nodes are killed, a machine is cut off and Solana moves away, `watch` stands over
//! it, and in the end the operator is gone and everybody leaves a frozen vault with what they had, to the lamport. The machines are this one and the L1 is the network's own, so its slots pass by themselves
//! while people are there and by a word at the end.

use std::process::Command;

use super::*;

/// Its faults are one of each kind but the member that is away for longer than the others keep, which takes more minutes than these: `rehearse::tests::the_gate_has_its_faults` says so.
const SEED: &str = "1032";
const MINUTES: &str = "4";

/// The ports of a rehearsal, all of them free, below those of the other networks here.
fn ports() -> u16 {
    const EACH: u16 = 266;
    let free = |p: u16| ["127.0.0.1", "127.0.0.2"].iter().all(|a| std::net::TcpListener::bind((*a, p)).is_ok());
    let first = (std::process::id() % 37) as u16;
    (0..37).map(|i| 10_000 + (first + i) % 37 * EACH).find(|b| (0..EACH).all(|i| free(b + i))).expect("ports for a rehearsal")
}

/// What is left of a rehearsal that failed: the statements that broke, what was said to the people who did not get through, and the end of each process's log.
fn says_why(results: &Path) {
    for d in std::fs::read_dir(results).unwrap().flatten().map(|d| d.path()) {
        let watch = std::fs::read_to_string(d.join("use-1/watch.log")).unwrap_or_default();
        watch.lines().filter(|l| l.contains("BROKEN")).for_each(|l| eprintln!("{l}"));
        eprintln!("{}", std::fs::read_to_string(d.join("use-1/result.json")).unwrap_or_default());
        // Whoever went the whole way has left no log.
        for l in std::fs::read_dir(d.join("use-1/people")).into_iter().flatten().flatten().map(|p| p.path().join("log")).filter(|l| l.is_file()) {
            eprintln!("--- {}\n{}", l.display(), std::fs::read_to_string(&l).unwrap_or_default());
        }
        for one in ["one", "two"] {
            let o = Command::new("bash").arg("-c").arg(r#"cd "$1" && tar xzf "logs-$2.tar.gz" && for l in *.kept-log; do echo "--- $2 $l"; tail -n 25 "$l" | cut -c1-600; rm "$l"; done"#).arg("_").arg(&d).arg(one).output().unwrap();
            eprintln!("{}", String::from_utf8_lossy(&o.stdout));
        }
    }
}

#[test]
fn a_network_is_used_broken_and_ended() {
    let dir = tempfile::Builder::new().prefix("solana-squared-rehearsal-").tempdir().unwrap();
    let verifier = std::env::var("DSIG_SOLANA_SBF_SO").expect("DSIG_SOLANA_SBF_SO names dsig_solana_sbf.so, the program that checks the proofs of private notes");
    let absolute = |p: &Path| std::fs::canonicalize(p).unwrap().to_string_lossy().into_owned();
    let at = absolute(dir.path());
    ["one", "two"].iter().for_each(|m| std::fs::create_dir(dir.path().join(m)).unwrap());
    let text = include_str!("rehearsal.toml").replace("BASE_PORT", &ports().to_string()).replace("VAULT", &absolute(&vault_program())).replace("VERIFIER", &absolute(Path::new(&verifier))).replace("DIR", &at);
    let plan = dir.path().join("rehearsal.toml");
    std::fs::write(&plan, text).unwrap();
    let done = Command::new(env!("CARGO_BIN_EXE_solana-squared"))
        .args(["rehearse", "run", "--minutes", MINUTES, "--people", "2", "--seed", SEED, "--every-fault", "--to-the-end", "--plan"])
        .arg(&plan)
        .status()
        .unwrap();
    let results = dir.path().join("gate/results");
    if !done.success() {
        says_why(&results);
        panic!("the rehearsal failed: what went wrong is above");
    }
    let one = std::fs::read_dir(&results).unwrap().next().unwrap().unwrap().path();
    let r: Value = serde_json::from_slice(&std::fs::read(one.join("use-1/result.json")).unwrap()).unwrap();
    println!("{r}");
    // A rehearsal in which nobody got through, or nothing was broken, shows nothing.
    assert!(num(&r["people"]["good"]) >= 2 && r["faults"].as_array().unwrap().len() >= 6, "{r}");
    assert!(num(&r["end"]["people_who_left"]) >= 2 && num(&r["batches"]) > 0, "{r}");
    assert!(["one", "two"].iter().all(|m| std::fs::read_dir(dir.path().join(m)).unwrap().next().is_none()), "`down` leaves nothing");
}
