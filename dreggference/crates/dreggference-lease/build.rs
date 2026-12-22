//! Compile the decision itself, including its proof obligations. The Rust
//! host checks the exact executable it launches, even when relocated.
use sha2::{Digest, Sha256};
use std::{env, fs, path::PathBuf, process::Command};

const LEAN: &str = "+leanprover/lean4:v4.37.0-rc2";

fn checked(command: &mut Command) {
    assert!(
        command.status().expect("elan toolchain required").success(),
        "{command:?}"
    );
}

fn main() {
    let project = PathBuf::from(std::env::var_os("CARGO_MANIFEST_DIR").unwrap()).join("../../..");
    let out = PathBuf::from(env::var_os("OUT_DIR").unwrap());
    let src = project.join("activities");
    let support = project.join("dsig-v2/lean");
    fs::create_dir_all(out.join("Dsig/Tactics")).unwrap();
    println!(
        "cargo:rerun-if-changed={}",
        support.join("Dsig/Tactics/StdAxioms.lean").display()
    );
    checked(
        Command::new("lean")
            .current_dir(support)
            .args([LEAN, "-j2", "-o"])
            .arg(out.join("Dsig/Tactics/StdAxioms.olean"))
            .arg("Dsig/Tactics/StdAxioms.lean"),
    );
    let mut link = Command::new("leanc");
    let executable = out.join("decision");
    link.args([LEAN, "-O1", "-o"]).arg(&executable);
    for module in [
        "Core",
        "Delivery",
        "Conditional",
        "ConditionalAudit",
        "ChargedLease",
        "ChargedLeaseAudit",
        "Statement",
        "StatementAudit",
        "LeaseDecision",
    ] {
        let file = format!("{module}.lean");
        println!("cargo:rerun-if-changed={}", src.join(&file).display());
        let mut lean = Command::new("lean");
        lean.current_dir(&src)
            .env("LEAN_PATH", &out)
            .args([LEAN, "-j2"]);
        if !module.ends_with("Audit") {
            let code = out.join(format!("{module}.c"));
            lean.arg("-o")
                .arg(out.join(format!("{module}.olean")))
                .arg("-c")
                .arg(&code);
            link.arg(code);
        }
        checked(lean.arg(file));
    }
    checked(&mut link);
    let digest = Sha256::digest(fs::read(&executable).unwrap());
    println!("cargo:rustc-env=DECISION_DIGEST={digest:x}");
}
