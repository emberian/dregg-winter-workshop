// SPDX-License-Identifier: AGPL-3.0-or-later
//! `solana-squared rehearse run`, whole: a network is made by the steps of a public one, people use it by its front while nodes are killed, a machine is cut off and Solana moves away, `watch` stands over
//! it, and in the end the operator is gone and everybody leaves a frozen vault with what they had, to the lamport. The machines are this one and the L1 is the network's own, so its slots pass by themselves
//! while people are there and by a word at the end.

use std::process::Command;

use super::*;

/// Its faults are one of each kind but the member that is away for longer than the others keep, which takes more minutes than these: `rehearse::tests::the_gate_has_its_faults` says so.
const SEED: &str = "1032";
const MINUTES: &str = "4";

/// The ports of a rehearsal, below those of the other networks here.
fn ports() -> u16 {
    block(10_000, 37, 267, &["127.0.0.1", "127.0.0.2"])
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

/// The two machines and every address are local. Only this test uses a
/// synthetic equity oracle address. There is no observation or settlement of
/// its outcome. The vault must actually consume the funding deposits.
fn rich_network(proof: bool) {
    let dir = tempfile::Builder::new().prefix("ssq-cohort-").tempdir().unwrap();
    let root = std::fs::canonicalize(dir.path()).unwrap();
    let verifier = std::fs::canonicalize(std::env::var("DSIG_SOLANA_SBF_SO").unwrap()).unwrap();
    let vault = std::fs::canonicalize(vault_program()).unwrap();
    for m in ["one", "two"] { std::fs::create_dir(root.join(m)).unwrap(); }
    let mode = if proof { "proof" } else { "committee" };
    let text = include_str!("rehearsal.toml")
        .replace("first_epoch = 1024", "max_seqs = 64\nfirst_epoch = 64")
        .replace("BASE_PORT", &ports().to_string()).replace("DIR", root.to_str().unwrap())
        .replace("VAULT", vault.to_str().unwrap()).replace("VERIFIER", verifier.to_str().unwrap());
    let plan = root.join("cohort.toml");
    std::fs::write(&plan, format!("rich = true\nsettled_by = \"{mode}\"\n{text}")).unwrap();
    let out = root.join("gate");
    let binary = env!("CARGO_BIN_EXE_solana-squared");
    let run = |what| Command::new(binary).args(["rehearse", what, "--plan"]).arg(&plan)
        .env("SSQ_ROBINHOOD_EQUITY_ORACLE", hex::encode([42; 20]))
        .env("SSQ_ROBINHOOD_EQUITY_SLOT", hex::encode([3; 32])).status().unwrap();
    let up = run("up");
    let again = || Command::new(binary).args(["cohort-seed", "--dir"]).arg(&out).args(["--timeout-secs", "60"]).output();
    let checks = up.success().then(|| [again(), again()]);
    let down = run("down");
    if !up.success() && out.join("results").exists() { says_why(&out.join("results")); }
    assert!(up.success() && down.success());
    let [a, b] = checks.unwrap().map(|r| {
        let r = r.unwrap();
        assert!(r.status.success(), "{}", String::from_utf8_lossy(&r.stderr));
        let report: Value = serde_json::from_slice(&r.stdout).unwrap();
        println!("{report}");
        assert_eq!(report["proof_settled"], proof);
        assert!(num(&report["batches"]) > 0 && num(&report["inbox"]) > 0);
        // Two on Ethereum's price, one on Base's, and the equity's. No anchors of Solana's slots are named, so no market on SOL is opened.
        assert_eq!(report["dealers"].as_array().unwrap().len(), 4);
        assert!(num(&report["densities"]) > 0 && num(&report["pqtr16_proof_bytes"]) > 0);
        assert!(num(&report["indicative_orders"]) >= 2);
        report
    });
    for k in ["directory", "venue", "kernel", "locked_dregg", "inbox"] {
        assert!(!a[k].is_null() && a[k] == b[k], "{k}");
    }
}

#[test]
fn rich_cohort_settles_by_proof() {
    rich_network(true);
}

#[test]
fn rich_cohort_with_committee_settlement() {
    rich_network(false);
}

/// Test deployment and circuit selection alone. This fixture is an executable
/// with no receipt for either pin. It must never advance the vault.
#[test]
fn custody_opens_under_the_two_named_circuits() {
    use solana_squared_node::l1::L1Rpc as _;
    let dir = tempfile::Builder::new().prefix("ssq-programs-").tempdir().unwrap();
    let root = std::fs::canonicalize(dir.path()).unwrap();
    for m in ["one", "two"] { std::fs::create_dir(root.join(m)).unwrap(); }
    let verifier = std::fs::canonicalize(std::env::var("DSIG_SOLANA_SBF_SO").unwrap()).unwrap();
    let fixture = Path::new(env!("CARGO_MANIFEST_DIR")).join("../../../dsig-v2/crates/dsig-lastproof/artifacts/wired-9.so");
    let text = include_str!("rehearsal.toml")
        .replace("first_epoch = 1024", "max_seqs = 64\nfirst_epoch = 64")
        .replace("BASE_PORT", &ports().to_string()).replace("DIR", root.to_str().unwrap())
        .replace("vault = \"VAULT\"", "custody = true").replace("VERIFIER", verifier.to_str().unwrap());
    let plan = root.join("custody.toml");
    std::fs::write(&plan, text).unwrap();
    let run = |what| Command::new(env!("CARGO_BIN_EXE_solana-squared")).args(["rehearse", what, "--plan"]).arg(&plan)
        .env("SOLANA_SQUARED_BATCH_CIRCUIT", "0b".repeat(32))
        .env("SOLANA_SQUARED_ESCAPE_CIRCUIT", "0e".repeat(32))
        .env("SOLANA_SQUARED_LAST_PROOF_SO", &fixture).status().unwrap();
    let up = run("up");
    let inspect = || -> Result<(), String> {
        let m = NetworkManifest::load(root.join("gate/rollout/network.toml"))?;
        let programs = m.custody.as_ref().ok_or("no custody vault")?;
        let l1 = SolanaRpcL1Client::from_manifest(&m, None, None)?;
        let verifier = solana_squared_node::config::decode_hex_exact::<32>("verifier", &m.genesis_pool.as_ref().ok_or("no pool")?.exit_verifier_hex)?;
        let ids = [m.program_id()?, programs.stake, m.trampoline_program_id()?.ok_or("no trampoline")?, programs.decider, verifier];
        let found = l1.rpc.accounts(&ids.map(Into::into))?;
        if found.len() != 5 || found.iter().any(|p| p.as_ref().is_none_or(|a| !a.executable)) { return Err("missing program".into()); }
        let h = l1.head()?;
        if h.frozen || h.batch != 0 || h.total == 0 || programs.batch_circuit != [11; 32] || programs.escape_circuit != [14; 32] {
            return Err(format!("wrong head or pins: {h:?}"));
        }
        let mut other = m;
        other.custody.as_mut().unwrap().batch_circuit = [12; 32];
        if SolanaRpcL1Client::from_manifest(&other, None, None)?.head().is_ok() { return Err("different circuit accepted".into()); }
        Ok(())
    };
    let result = up.success().then(inspect);
    let down = run("down");
    assert!(up.success() && down.success());
    result.unwrap().unwrap();
}
