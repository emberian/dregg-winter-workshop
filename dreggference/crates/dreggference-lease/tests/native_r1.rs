//! Run after building the registered native buyer and native model checker.
//! Supply executables explicitly so this test never downloads a model,
//! acquires funding or connects to an existing deployment.
use std::{env, process::Command};

#[test]
#[ignore = "private R1 model, Vulkan worker, Anvil, cached solc and warm private sketch"]
fn buyer_departure() {
    let mut run = Command::new(env!("CARGO_BIN_EXE_dreggference-lease"));
    assert!(
        env::var_os("DWW_PERSONAL_CHARGE").is_some(),
        "set DWW_PERSONAL_CHARGE"
    );
    run.arg("exercise");
    for name in [
        "DWW_BUYER",
        "DWW_WORKER",
        "DREGG_BONSAI_2B_GGUF",
        "DWW_R1_VERIFIER",
    ] {
        run.arg(env::var_os(name).unwrap_or_else(|| panic!("missing {name}")));
    }
    run.args(["--case", "all"]);
    if let Some(binary) = env::var_os("DWW_FAEST_RELEASE") {
        run.arg("--faest").arg(binary);
    }
    assert!(run.status().unwrap().success());
}
