// SPDX-License-Identifier: AGPL-3.0-or-later
//! The Solana redeploy, rehearsed whole against a validator on a loopback address.
//!
//! `fi-stack deploy dreggference/web/ops/network/localnet.json RUN` builds the core program, the
//! verifier and the court from the tree, deploys them under fresh ids, initializes the pool, its
//! verifier keys, mints and swap pool, funds and enrols an operator, then pays one deposit, one
//! JoinSplit with a public withdrawal and one PayWord close with proofs from this build, and
//! rebuilds a relay ledger from the pool's logs alone. The test passes when every step did and
//! the rebuilt ledger ends at the pool's own leaf count and root.
//!
//! The caller provides the cluster and the toolchain: `SOLANA_RPC` (a `solana-test-validator`
//! on 127.0.0.1 with the SPL Token-Swap program cloned from Devnet), `SOLANA_BIN` (the directory
//! of `solana`, `solana-keygen` and `cargo-build-sbf`), `TREE` (this repository) and `SBF_TARGET`
//! (a directory for the three SBF target directories). `FI_REDEPLOY_RUN` names a new run
//! directory to keep; otherwise one is made under the system temporary directory.
use serde_json::Value;
use std::path::PathBuf;
use std::process::Command;

#[test]
#[ignore = "needs a loopback solana-test-validator (SOLANA_RPC), SOLANA_BIN, TREE and SBF_TARGET"]
fn localnet_redeploy_enrols_pays_and_rebuilds() {
    let description = PathBuf::from(env!("CARGO_MANIFEST_DIR"))
        .join("../../web/ops/network/localnet.json")
        .canonicalize()
        .unwrap();
    let run = std::env::var_os("FI_REDEPLOY_RUN").map(PathBuf::from).unwrap_or_else(|| {
        std::env::temp_dir().join(format!("fi-redeploy-{}", std::process::id()))
    });
    let status = Command::new(env!("CARGO_BIN_EXE_fi-stack"))
        .arg("deploy")
        .arg(&description)
        .arg(&run)
        .status()
        .unwrap();
    let record = std::fs::read_to_string(run.join("deploy-deploy.json")).unwrap_or_default();
    assert!(status.success(), "fi-stack deploy failed; see {} and {}/logs", record, run.display());
    let read = |name: &str| -> Value {
        serde_json::from_slice(&std::fs::read(run.join(name)).unwrap()).unwrap()
    };
    let journeys = read("journeys.json");
    for step in ["deposit", "memo", "joinsplit", "payword_deposit", "payword"] {
        assert!(journeys[step].is_string(), "journeys.json lacks the {step} signature");
    }
    let rebuilt = read("rebuild.json");
    assert_eq!(rebuilt["leaves"], rebuilt["pool_leaves"]);
    assert_eq!(rebuilt["root"], rebuilt["pool_root"]);
    let network = read("solana/network.json");
    assert_eq!(network["solana"]["cluster"], "local");
    assert_eq!(network["solana"]["program"], read("solana/deployment.json")["programs"][0]["program"]);
}
